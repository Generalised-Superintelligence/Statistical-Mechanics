module

public import Continuum.IntervalDensityCore
public import Continuum.IntervalArea
public import Continuum.HalfResponse

/-!
# The direct spectral shift of the interval, with logarithmic endpoint control
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped Classical
open Continuum.SpectrumCount (domain)
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.Band (Window data)
open Continuum.RoundWindow (reference)
open Continuum.IntervalBalance (core)
open Continuum.ScaledMixed (scale)
open Continuum.TiltBound (tilt)
namespace Continuum.IntervalDensity

abbrev spectrum (r : ℝ) := data (core r) (reference ℝ)

def density (r : ℝ) : ℝ → ℂ := centered (spectrum r).level

private theorem entropy_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} {F G : (ℝ → ℝ) → ℝ} {α : ℝ}
    (p : 0 < α) (x : CutTrace.Represents A F) (y : CutTrace.Represents A G) :
    F (Renyi.entropy α) = G (Renyi.entropy α) := by
  obtain ⟨q,h,K,_,w⟩ := EntropyBudget.control p
  have j := EntropyBudget.bound p h w x y (M:=0)
    (by rw [sub_self]; exact TraceExcess.free _ _)
  rwa [mul_zero,abs_nonpos_iff,sub_eq_zero] at j

private theorem entropy_move {α : ℝ} (p : 0 < α) (D Γ : Window ℝ) (a : ℝ) :
    Band.trace (Band.move D a) Γ (Renyi.entropy α) = Band.trace D Γ (Renyi.entropy α) := by
  rw [SignedDuality.exchange _ _ (CutTrace.entropy p),
    SignedDuality.exchange D Γ (CutTrace.entropy p)]
  have u := ShiftedBand.unit Γ a
  have v : Mixer.UnitaryMap (adjoint (ShiftedBand.mode Γ a)) := by
    rw [Mixer.UnitaryMap,adjoint_adjoint]
    exact ⟨u.2,u.1⟩
  have j := CutTrace.unitary v (Band.represents Γ D)
  rw [OrthogonalJoin.embed,adjoint_adjoint,ShiftedBand.conjugate] at j
  exact entropy_unique p (Band.represents _ _) j

private theorem entropy_agrees {α : ℝ} (p : 0 < α) (D X Γ : Window ℝ)
    (h : D.region =ᵐ[(volume : Measure ℝ)] X.region) :
    Band.trace D Γ (Renyi.entropy α) = Band.trace X Γ (Renyi.entropy α) := by
  have E : Band.kernel Γ D = Band.kernel Γ X := by
    apply ContinuousLinearMap.coe_injective
    apply (ext_inner_map _ _).mp
    intro f
    change ⟪Band.kernel Γ D f,f⟫_ℂ = ⟪Band.kernel Γ X f,f⟫_ℂ
    rw [Band.diagonal,Band.diagonal,setIntegral_congr_set h]
  rw [SignedDuality.exchange D Γ (CutTrace.entropy p),
    SignedDuality.exchange X Γ (CutTrace.entropy p)]
  have z := Band.represents Γ D
  rw [E] at z
  exact entropy_unique p z (Band.represents _ _)

theorem entropy_scale {α r : ℝ} (p : 0 < α) (h : 0 < r) :
    Band.trace (core r) (reference ℝ) (Renyi.entropy α) =
      Band.trace (scale (reference ℝ) r) (reference ℝ) (Renyi.entropy α) := by
  have e : (Band.move (scale (reference ℝ) r) r).region = Ioo 0 (2*r) := by
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      IntervalExcess.translate (mul_pos (by norm_num : (0:ℝ) < 2) h)
  have w : (core r).region =ᵐ[(volume : Measure ℝ)] (Band.move (scale (reference ℝ) r) r).region := by
    rw [e]
    exact Ioo_ae_eq_Ico.symm
  rw [entropy_agrees p _ _ _ w,entropy_move p]

theorem entropy_growth {α : ℝ} (p : 0 < α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r : ℝ in atTop,
      Band.trace (core r) (reference ℝ) (Renyi.entropy α) ≤ M*Real.log (2+r) := by
  let a := RoundWindow.atlas ℝ
  let L := EntropyArea.leading a a α
  let B := TraceExcess.weight α *
      VarianceArea.coefficient (reference ℝ).region (reference ℝ).region
        (ProjectedArea.half a) (ProjectedArea.half a) +
      ((2*Real.pi)^0)⁻¹ * IntervalExcess.constant α *
        CauchyPair.slope (ProjectedArea.half a) (ProjectedArea.half a)
  obtain ⟨k,C,j,c,g⟩ := IntervalArea.expansion a a p RoundWindow.smooth RoundWindow.smooth
    (n:=0) (by simp : Module.finrank ℝ ℝ = 0+1)
  refine ⟨|L|+|B|+C,by positivity,?_⟩
  filter_upwards [g,eventually_ge_atTop (max 1 (Real.exp 1))] with r w t
  have u : 1 ≤ r := (le_max_left _ _).trans t
  have z : Real.exp 1 ≤ r := (le_max_right _ _).trans t
  have l : 1 ≤ Real.log (2+r) := by
    have k := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 2+r)
    simpa only [Real.log_exp] using k
  have h := Real.log_le_log (zero_lt_one.trans_le u) (show r ≤ 2+r by linarith)
  have v : |Band.trace (scale (reference ℝ) r) (reference ℝ) (Renyi.entropy α) -
        (L * Real.log r + B)| ≤ C := by
    refine le_trans ?_ (mul_le_of_le_one_right c (Real.rpow_le_one_of_one_le_of_nonpos u (neg_nonpos.mpr j.le)))
    simpa only [pow_zero,div_one,L,B] using w
  rw [entropy_scale p (zero_lt_one.trans_le u)]
  calc
    _ ≤ L*Real.log r+B+C := by
      have V := le_abs_self (Band.trace (scale (reference ℝ) r) (reference ℝ) (Renyi.entropy α)-(L*Real.log r+B))
      linarith
    _ ≤ |L| * Real.log (2+r) + |B| * Real.log (2+r) + C * Real.log (2+r) := by
      have X := mul_le_mul (le_abs_self L) h (Real.log_nonneg u) (abs_nonneg L)
      have Y := mul_le_mul (le_abs_self B) l (show 0 ≤ (1:ℝ) by norm_num) (abs_nonneg B)
      have Z := mul_le_mul_of_nonneg_left l c
      linarith
    _ = _ := by ring

theorem moment {q : ℝ} (p : q ∈ Ioo (0:ℝ) 1) (r : ℝ) :
    Summable (fun i => min ((spectrum r).level i) (1-(spectrum r).level i)^q) ∧
    (∑' i, min ((spectrum r).level i) (1-(spectrum r).level i)^q) ≤
      8*Band.trace (core r) (reference ℝ) (Renyi.entropy (q/2)) := by
  let d := spectrum r
  have w := (RenyiTrace.bounds d (Renyi.admissible (half_pos p.1))).2.mul_left 8
  have k (i : d.I) := entropy_dominates p (d.interval i)
  have l := w.of_nonneg_of_le (fun i => Real.rpow_nonneg
    (le_min (d.interval i).1 (sub_nonneg.mpr (d.interval i).2)) _) k
  refine ⟨l,?_⟩
  have H := l.tsum_le_tsum k w
  rw [tsum_mul_left] at H
  exact H

theorem tails (q : ℝ) (p : q ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r : ℝ in atTop,
      Tails domain (density r) q (M*Real.log (2+r)) := by
  obtain ⟨A,a,g⟩ := entropy_growth (half_pos p.1)
  refine ⟨16*A,by positivity,?_⟩
  filter_upwards [g] with r h
  let d := spectrum r
  obtain ⟨m,n⟩ := moment p r
  have y := centered_tails (FermiSpectrum.trace d).summable d.interval p.1 p.2.le m
  have B : 2*(∑' i, min (d.level i) (1-d.level i)^q) ≤ 16*A*Real.log (2+r) := by
    linarith
  refine ⟨y.supported,y.measurable,y.integrable,?_,?_⟩
  · intro w k
    exact (y.left w k).trans (mul_le_mul_of_nonneg_right B (Real.rpow_nonneg k.1.le _))
  intro w k
  exact (y.right w k).trans (mul_le_mul_of_nonneg_right B (Real.rpow_nonneg k.1.le _))

theorem variance (r : ℝ) :
    coefficient domain (density r) VarianceResolvent.variance =
      (Band.trace (core r) (reference ℝ) VarianceResolvent.variance : ℂ) :=
  centered_variance (FermiSpectrum.trace (spectrum r)).summable (spectrum r).interval

theorem entropy {α : ℝ} (p : 0 < α) (r : ℝ) :
    coefficient domain (density r) (Renyi.entropy α) =
      (Band.trace (core r) (reference ℝ) (Renyi.entropy α) : ℂ) :=
  centered_entropy (FermiSpectrum.trace (spectrum r)).summable (spectrum r).interval
    (spectrum r).powers p

theorem resolvent (r v : ℝ) :
    coefficient domain (density r) (RealResolvent.test (tilt v)) =
      HalfResponse.J r v / (↑(1+tilt v : ℝ) : ℂ) := by
  let z := tilt v
  let D := core r
  let Γ := reference ℝ
  let d := spectrum r
  have h := TiltBound.domain v
  have k := IntervalShift.substitution D Γ h
  rw [IntervalShift.trace_difference D Γ h] at k
  have nz : (↑(1+z : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show 1+z ≠ 0 by linarith)
  rw [density, centered_resolvent (FermiSpectrum.trace d).summable d.interval h]
  unfold HalfResponse.J IntervalResponse.shift
  change (↑(∑' i, RealResolvent.test z (d.level i)) : ℂ) -
    (↑(∑' i, d.level i) : ℂ) * (↑(RealResolvent.test z 1) : ℂ) =
      (↑(Band.trace D Γ (fun t => (1+z)*(t/(1+z*t))-t)) : ℂ) / (↑(1+z : ℝ) : ℂ)
  rw [← k]
  change _ = (↑((1+z)*(∑' i, RealResolvent.test z (d.level i))-(∑' i, d.level i)) : ℂ) /
    (↑(1+z : ℝ) : ℂ)
  rw [RealResolvent.test,mul_one,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_sub,Complex.ofReal_mul]
  field_simp

theorem excess {α : ℝ} (p : 0 < α) (r : ℝ) :
    coefficient domain (density r) (Renyi.entropy α) -
      (↑(TraceExcess.weight α):ℂ)*coefficient domain (density r) VarianceResolvent.variance =
      (IntervalExcess.line α (2*r) : ℂ) := by
  rw [entropy p,variance,← Complex.ofReal_mul,← Complex.ofReal_sub]
  change _ = (TraceExcess.value α (core r) (reference ℝ) : ℂ)
  rw [TraceExcess.value,TraceExcess.excess,mul_comm]

theorem response_growth :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r : ℝ in atTop,
      ‖HalfResponse.J r 1‖ ≤ M*Real.log (2+r) := by
  let z := tilt 1
  have h := TiltBound.domain 1
  obtain ⟨A,a,g⟩ := tails (1/2) (by constructor <;> norm_num)
  refine ⟨‖(↑(1+z : ℝ):ℂ)‖ * RealResolvent.price z^2*A,by positivity,?_⟩
  filter_upwards [g] with r k
  have j : ‖coefficient domain (density r) (RealResolvent.test z)‖ ≤
      RealResolvent.price z^2*(A*Real.log (2+r)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (LogResolvent.mass k) (sq_nonneg _))
    unfold coefficient
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (k.integrable.norm.const_mul _)
    filter_upwards [k.supported] with t x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,RealResolvent.derivative h x,
      abs_of_pos (by have := RealResolvent.positive h x; positivity),one_div,← inv_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by have := RealResolvent.positive h x; positivity)
        (LogResolvent.inverse h x) _) (norm_nonneg _)
  rw [resolvent] at j
  have n : (↑(1+z : ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show 1+z ≠ 0 by linarith)
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr n)] at j
  exact j.trans_eq (by ring)

end Continuum.IntervalDensity
