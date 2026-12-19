module

public import Dipolar.CheckerBound
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A heat-kernel margin for the first supporting line

The simpler density bound by one loses slightly too much at the
first width crossing. Keep an extra factor 11/10 for heat times
above one. All subsequent comparisons use rational constants.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open Dipolar.PlaneKernel Dipolar.MixedSymbol Dipolar.Stationary
open Dipolar.SpectralDensity Dipolar.SpectralLaw Dipolar.SpectralGap
open Dipolar.PlaneEnergy Dipolar.LineGain Dipolar.CheckerBound

namespace Dipolar.TiltedHeat

theorem weight {t : ℝ} (ht : 1 ≤ t) : 11/10 ≤ density t := by
  rw [density,le_div_iff₀ gamma_bounds.1]
  apply le_trans _ (one_le_rpow ht (show (0:ℝ) ≤ 3/2-1 by norm_num))
  rw [gamma,show (3:ℝ)/2=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  linarith only [show √π ≤ 20/11 from sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_d2]⟩]

theorem point {t : ℝ} (ht : 1 ≤ t) (x y : ℝ) :
    exp (-2*t) * (55/32 * corner x y) ≤ integrandSum x y t := by
  have p : 0 < t := lt_of_lt_of_le one_pos ht
  have small : exp (-t) ≤ 3/8 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos t)]
    linarith only [exp_one_gt_d9,exp_le_exp.mpr ht]
  have h := ThetaGap.strong (exp_pos _) small
  have nn (z : ℝ) : 0 ≤ 5/4 * exp (-t) * (1+cos z) :=
    mul_nonneg (by positivity) (by linarith [neg_one_le_cos z])
  have b := mul_le_mul (h x) (h y) (nn y) ((nn x).trans (h x))
  rw [factorization p]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight ht)
    (mul_nonneg ((nn x).trans (h x)) ((nn y).trans (h y))))
  rw [show -2*t = -t + -t by ring,exp_add,corner,difference,difference]
  linarith only [b]

theorem heat (x y : ℝ) : (9/80:ℝ) * corner x y ≤ symbol x y := by
  have p : (2:ℝ)/15 ≤ exp (-2) := by
    rw [exp_neg,inv_eq_one_div,le_div_iff₀ (exp_pos _),show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  have a := MixedSymbol.integrable x y
  have r : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] integrandSum x y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact MixedSymbol.nonnegative ht x y
  rw [representation]
  refine le_trans ?_ (setIntegral_mono_set a nonneg (Eventually.of_forall fun _ h => r h))
  refine le_trans ?_ (setIntegral_mono_on
    ((integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 1).mul_const (55/32 * corner x y))
    (a.mono_set r) measurableSet_Ioi (fun t ht => point (le_of_lt ht) x y))
  rw [integral_mul_const,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0),mul_one]
  linarith only [mul_le_mul_of_nonneg_right p (corner_nn x y),corner_nn x y]

theorem square_gap (t : Torus.Space) :
    9/80 * square t ≤ ∑' a, interaction a * product a t := by
  obtain ⟨x,y,e,f⟩ := SpectralGap.transverse t
  simp_rw [e,f]
  exact heat x y

theorem bound {C : Site → ℝ} (c : Correlation C) :
    (9/80:ℝ) * cost C ≤ ∑' a, interaction a * excess C a := by
  obtain ⟨ν,p⟩ := exists_law c
  have i := int_product ν
  have s := summable_norm ν
  rw [← square_eq p,← integral_const_mul]
  refine (integral_mono ((square_integrable ν).const_mul _) (sum_integrable i s)
    square_gap).trans_eq ?_
  rw [← integral_tsum_of_summable_integral_norm i s]
  simp_rw [paired c p]
  have r := excess_sum c
  have rr : Summable (fun a => interaction (reflect a) * excess C (reflect a)) :=
    r.comp_injective reflect.injective
  rw [tsum_div_const,r.tsum_add rr,reflect.tsum_eq (fun a => interaction a * excess C a)]
  ring

variable {μ : Measure Config} [IsProbabilityMeasure μ] {J : ℝ} {h : ℕ}

theorem reserve (inv : Invariant μ) : (9/160:ℝ) * cost (pair μ) ≤ residual (pair μ) := by
  unfold PlaneEnergy.residual
  linarith only [bound (correlation inv)]

theorem lower (inv : Invariant μ) (w : choice J h) :
    reference J h + (9/160 - gain J h) * cost (pair μ) ≤ energy μ J 0 := by
  have m : 0 ≤ ∫ x, price J h x ∂μ := integral_nonneg (price_nonneg w)
  have a := (line_defect inv J false).1
  have b := (line_defect inv J true).1
  rw [physical inv]
  rw [price_mean inv] at m
  unfold defect at a b
  unfold reference gain at *
  linarith only [reserve inv,m,a,b]

end Dipolar.TiltedHeat
