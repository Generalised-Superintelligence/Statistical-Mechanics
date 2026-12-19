module

public import Dipolar.IntervalPairs

/-!
# The corner term for an alternating rectangle

The Laplace representation separates the sides of the rectangle.
The endpoint comparison is applied before integration.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SpectralGap (sign sign_eq sign_neg sign_zero sign_norm)
open Dipolar.PlaneEnergy (sign_add sign_square)
open MeasureTheory Set Dipolar.PlaneKernel Dipolar.IntervalPairs
namespace Dipolar.CornerIntegral

def weight (m n : ℕ) (a : Site) := loss m a.1 * loss n a.2
def corner (m n : ℕ) := ∑' a, interaction a * weight m n a
def term (m n : ℕ) (a : Site) (t : ℝ) :=
  density t * exp (-(radiusSq a * t)) * weight m n a
def sumAt (m n : ℕ) (t : ℝ) := ∑' a, term m n a t

theorem bound (m n : ℕ) (a : Site) : ‖weight m n a‖ ≤ (m:ℝ) * n := by
  rw [weight,norm_mul]
  exact mul_le_mul (IntervalPairs.bound _ _) (IntervalPairs.bound _ _) (norm_nonneg _) (by positivity)

theorem summable (m n : ℕ) : Summable (fun a => interaction a * weight m n a) :=
  SpectralGap.abs_sum (bound m n)

theorem integrable (m n : ℕ) (a : Site) : IntegrableOn (term m n a) (Ioi 0) := by
  by_cases h : a = (0,0)
  · unfold term
    simp [h,weight,zero,IntegrableOn]
  exact (radial_int h).mul_const _

theorem integral_eq (m n : ℕ) (a : Site) :
    (∫ t in Ioi 0, term m n a t) = interaction a * weight m n a := by
  by_cases h : a = (0,0)
  · simp [h,term,weight,zero]
  rw [← radial_eq h,← integral_mul_const]
  rfl

theorem norm_sum (m n : ℕ) :
    Summable (fun a => ∫ t in Ioi 0, ‖term m n a t‖) := by
  refine (PlaneKernel.summable.mul_right ((m:ℝ)*n)).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) fun a => ?_
  by_cases h : a = (0,0)
  · simp [h,term,weight,zero,origin]
  have e : (∫ t in Ioi 0, ‖term m n a t‖) =
      (∫ t in Ioi 0, density t * exp (-(radiusSq a * t))) * ‖weight m n a‖ := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [term,norm_mul,Real.norm_of_nonneg (mul_nonneg (density_nn ht) (exp_pos _).le)]
  rw [e,radial_eq h]
  exact mul_le_mul_of_nonneg_left (bound _ _ _) (nonnegative a)

theorem integral (m n : ℕ) : corner m n = ∫ t in Ioi 0, sumAt m n t := by
  rw [corner]
  simp_rw [← integral_eq]
  exact integral_tsum_of_summable_integral_norm (integrable m n) (norm_sum m n)

theorem factorization (m n : ℕ) {t : ℝ} (p : 0 < t) :
    sumAt m n t = density t *
      (WindowMinimum.excess (exp (-t)) m * WindowMinimum.excess (exp (-t)) n) := by
  have v := exp_pos (-t)
  have l := exp_lt_one_iff.mpr (neg_neg_of_pos p)
  have a := gaussian_loss v l m
  have b := gaussian_loss v l n
  rw [← a.tsum_eq,← b.tsum_eq,tsum_mul_tsum_of_summable_norm
    a.summable.norm b.summable.norm,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [term,weight,radiusSq,add_mul,neg_add,exp_add,MixedSymbol.gaussian_exp,MixedSymbol.gaussian_exp]
  ring

theorem finite (m n : ℕ) : IntegrableOn (sumAt m n) (Ioi 0) :=
  sum_integrable (integrable m n) (norm_sum m n)

theorem minimum {m n : ℕ} (a : 0 < m) (b : 0 < n) : corner 2 2 ≤ corner m n := by
  rw [integral,integral]
  refine setIntegral_mono_on (finite 2 2) (finite m n) measurableSet_Ioi ?_
  intro t h
  have p : 0 < t := h
  have e := exp_pos (-t)
  have l := exp_lt_one_iff.mpr (neg_neg_of_pos p)
  obtain ⟨u,v⟩ := WindowMinimum.minimum e l a
  have w := (WindowMinimum.minimum e l b).2
  rw [factorization _ _ p,factorization _ _ p]
  exact mul_le_mul_of_nonneg_left (mul_le_mul v w u (u.trans v)) (density_nn p)

end Dipolar.CornerIntegral
