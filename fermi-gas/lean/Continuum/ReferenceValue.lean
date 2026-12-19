module

public import Continuum.LogisticCoordinate

/-!
# Resolvent and logarithmic determinant coefficients
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Real (exp log)
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.SpectrumCount (domain)
open Continuum.LogisticLaw (logit)
open Real (sigmoid)
open Continuum.LogisticLaw (density)
open Continuum.LogShift (reference)
open Continuum.RealResolvent (test)
open Continuum.LogResolvent (ell)
namespace Continuum.ReferenceValue

variable {z : ℝ}

theorem translated (p : -1 < z) (x : ℝ) :
    sigmoid (x+log (1+z)) = (1+z)*sigmoid x / (1+z*sigmoid x) := by
  have k : 0 < 1+z := by linarith
  have s : 0 < 1+exp (-x) := by positivity
  have v : 0 < 1+z+exp (-x) := by positivity
  rw [Real.sigmoid_def,Real.sigmoid_def,neg_add,Real.exp_add,Real.exp_neg (log _),
    Real.exp_log k]
  generalize hw : exp (-x) = y at s v ⊢
  have j : 1+z*(1+y)⁻¹=(1+z+y)/(1+y) := by field_simp; ring
  have l : 1+y*(1+z)⁻¹=(1+z+y)/(1+z) := by field_simp
  rw [j,l]
  field_simp

theorem rescale (p : -1 < z) (x : ℝ) :
    deriv (test z) (sigmoid x) * density x = density (x + log (1+z))/(1+z) := by
  have k : 0 < 1+z := by linarith
  have v := RealResolvent.positive p (RenyiMean.interior x)
  rw [RealResolvent.derivative p (RenyiMean.interior x),density,density,translated p x]
  field_simp
  ring

theorem centered (c : ℝ) :
    (∫ x, -x * density (x+c)) = c := by
  have e := LogisticCoordinate.middle
  have i := LogisticCoordinate.mass
  have h : (∫ x, density x * (-x) + density x*c) = c := by
    rw [integral_add e.1 (i.1.mul_const c),integral_mul_const,e.2,i.2,one_mul,zero_add]
  refine Eq.trans ?_ h
  rw [← integral_add_right_eq_self (fun x => density x * (-x) + density x*c) c]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

theorem resolvent (p : -1 < z) :
    coefficient domain LogShift.density (test z) =
      Complex.ofReal (log (1+z)/(1+z)) := by
  rw [LogisticCoordinate.transfer]
  simp_rw [rescale p,← mul_div_assoc,integral_div,centered]

def gap (c x : ℝ) := sigmoid (x+c) - sigmoid x

theorem reflect (c x : ℝ) : gap c (-c-x) = gap c x := by
  rw [gap,gap,show -c-x+c = -x by ring,show -c-x = -(x+c) by ring,
    Real.sigmoid_neg,Real.sigmoid_neg]
  ring

theorem velocity (p : -1 < z) (x : ℝ) :
    deriv (ell z) (sigmoid x) * density x = gap (log (1+z)) x := by
  rw [LogResolvent.derivative p (RenyiMean.interior x),gap,translated p,density]
  have v := RealResolvent.positive p (RenyiMean.interior x)
  field_simp
  ring

theorem primitive (p : -1 < z) (x : ℝ) :
    HasDerivAt (fun t => log (1+z) * ell z (sigmoid t))
      (log (1+z)*gap (log (1+z)) x) x := by
  rw [← velocity p]
  exact (((TraceTests.logarithm p).derivative _ (RenyiMean.interior x)).hasDerivAt.comp x
    (Real.hasDerivAt_sigmoid x)).const_mul _

theorem moment (p : -1 < z) :
    Integrable (fun x => -x * gap (log (1+z)) x) := by
  have e := LogResolvent.log_finite (LogShift.tails zero_lt_one) p
  simp only [LogShift.density,← Complex.ofReal_mul] at e
  have c : Integrable (fun t => deriv (ell z) t * reference t) domain := e.re
  refine ((LogisticCoordinate.finite _).mp c).congr (ae_of_all _ fun x => ?_)
  simp only [LogisticCoordinate.inverse,← velocity p]
  ring

/-- Reflection about the midpoint of the two displaced Fermi profiles
computes the first moment without differentiating in the parameter. -/
theorem logarithm (p : -1 < z) :
    coefficient domain LogShift.density (ell z) =
      Complex.ofReal ((log (1+z))^2/2) := by
  let c := log (1+z)
  let f := fun x => -x * gap c x
  have i : Integrable f := moment p
  have a (x : ℝ) : f x + f (-c-x) = c*gap c x := by
    unfold f
    rw [reflect]
    ring
  have d : Integrable (fun x => c*gap c x) := by
    simp_rw [← a]
    exact i.add (i.comp_sub_left (-c))
  have b : Tendsto (fun t => c*ell z (sigmoid t)) atBot (𝓝 0) := by
    have s : ContinuousAt (ell z) 0 := by
      unfold ell;fun_prop (disch := simp)
    simpa [ell] using (s.tendsto.comp Real.tendsto_sigmoid_atBot).const_mul c
  have t : Tendsto (fun t => c*ell z (sigmoid t)) atTop (𝓝 (c*c)) := by
    have k : 0 < 1+z := by linarith
    have s : ContinuousAt (ell z) 1 := by
      unfold ell;fun_prop (disch := simpa using k.ne')
    simpa [ell,c] using (s.tendsto.comp Real.tendsto_sigmoid_atTop).const_mul c
  have e := integral_of_hasDerivAt_of_tendsto (primitive p) d b t
  change (∫ x, c * gap c x) = c*c - 0 at e
  simp_rw [← a] at e
  rw [integral_add i (i.comp_sub_left _),integral_sub_left_eq_self] at e
  rw [LogisticCoordinate.transfer]
  simp_rw [velocity p]
  exact congrArg Complex.ofReal (show (∫ x, f x) = c^2/2 by linarith)

theorem vanish {l : Filter ℝ} (p : Tendsto abs l atTop) :
    Tendsto (fun x => -x*density x) l (𝓝 0) := by
  have s := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp p
  simp only [Real.rpow_one,neg_one_mul] at s
  refine squeeze_zero_norm (fun x => ?_) s
  rw [norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_of_nonneg (LogisticLaw.positive x)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [density,← Real.sigmoid_neg]
  rcases le_total 0 x with k|k
  · rw [abs_of_nonneg k,← Real.sigmoid_mul_rexp_neg]
    exact (mul_le_of_le_one_left (mul_nonneg (Real.sigmoid_nonneg x) (Real.exp_nonneg _))
      (Real.sigmoid_le_one _)).trans
      (mul_le_of_le_one_left (Real.exp_nonneg _) (Real.sigmoid_le_one _))
  have h := Real.sigmoid_mul_rexp_neg (-x)
  rw [neg_neg] at h
  rw [abs_of_nonpos k,neg_neg]
  exact (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)).trans
    (h.symm.le.trans (mul_le_of_le_one_left (Real.exp_nonneg _) (Real.sigmoid_le_one _)))

theorem variance :
    coefficient domain LogShift.density VarianceResolvent.variance = 1 := by
  let f := VarianceResolvent.variance
  let m := fun x => -x * (deriv f (sigmoid x) * density x)
  have e := VarianceResolvent.finite (LogShift.tails zero_lt_one)
  simp only [LogShift.density,← Complex.ofReal_mul] at e
  have c : Integrable (fun t => deriv f t * reference t) domain := e.re
  have i : Integrable m := by
    refine ((LogisticCoordinate.finite _).mp c).congr (ae_of_all _ fun x => ?_)
    simp only [m,LogisticCoordinate.inverse]
    ring
  have h (x : ℝ) : HasDerivAt (fun y => -y*density y) (m x - density x) x := by
    have j : HasDerivAt density (deriv f (sigmoid x)*density x) x :=
      (TraceTests.variance.derivative _ (RenyiMean.interior x)).hasDerivAt.comp x
        (Real.hasDerivAt_sigmoid x)
    rw [show m x - density x = -1*density x + -x*(deriv f (sigmoid x)*density x)
      by unfold m;ring]
    exact (hasDerivAt_id' x).neg.mul j
  have a := LogisticCoordinate.mass
  have j := integral_of_hasDerivAt_of_tendsto h (i.sub' a.1)
    (vanish tendsto_abs_atBot_atTop) (vanish tendsto_abs_atTop_atTop)
  rw [integral_sub i a.1,a.2,sub_zero,sub_eq_zero] at j
  rw [LogisticCoordinate.transfer]
  exact (congrArg Complex.ofReal j).trans Complex.ofReal_one

end Continuum.ReferenceValue
