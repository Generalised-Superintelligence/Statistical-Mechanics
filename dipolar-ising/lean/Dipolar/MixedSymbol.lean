module

public import Dipolar.PlaneKernel

/-!
# A positive mixed symbol with a rational margin

The two cosine differences vanish on the axes. Their product summed
with the inverse cube factors into a product of nonnegative heat kernel
differences. Retaining only times beyond one gives a uniform estimate.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta Dipolar.PlaneKernel

namespace Dipolar.MixedSymbol

def difference (t x : ℝ) := theta (exp (-t)) x - theta (exp (-t)) π
def integrandSum (x y t : ℝ) := ∑' a, integrand x y a t
def symbol (x y : ℝ) := ∑' a, interaction a * mixed a x y
def corner (x y : ℝ) := (1 + cos x) * (1 + cos y)

theorem corner_nn (x y : ℝ) : 0 ≤ corner x y :=
  mul_nonneg (by linarith [neg_one_le_cos x]) (by linarith [neg_one_le_cos y])

theorem gaussian_exp (k : ℤ) (t : ℝ) :
    gaussian (exp (-t)) k = exp (-((k:ℝ)^2*t)) := by
  rw [gaussian,← Real.exp_nat_mul,Nat.cast_pow]
  have e : (k.natAbs:ℝ) ^ 2 = (k:ℝ)^2 := by
    have h : (k.natAbs:ℝ) = |(k:ℝ)| := by
      simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs k)
    rw [h,sq_abs]
  rw [e,mul_neg]

theorem diff_series {t : ℝ} (p : 0 < t) (x : ℝ) :
    HasSum (fun k : ℤ => gaussian (exp (-t)) k * delta k x) (difference t x) := by
  have s := gaussian_sum (exp_pos (-t)) (exp_lt_one_iff.mpr (by linarith))
  simp only [delta,mul_sub]
  exact (cosine_sum s (fun k => k*x)).hasSum.sub (cosine_sum s (fun k => k*π)).hasSum

theorem factorization {t : ℝ} (p : 0 < t) (x y : ℝ) :
    integrandSum x y t = density t * (difference t x * difference t y) := by
  have a := diff_series p x
  have b := diff_series p y
  rw [← a.tsum_eq,← b.tsum_eq,tsum_mul_tsum_of_summable_norm
    a.summable.norm b.summable.norm,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [integrand,mixed,radiusSq,add_mul,neg_add,exp_add,gaussian_exp,gaussian_exp]
  ring

theorem integrable (x y : ℝ) : IntegrableOn (integrandSum x y) (Ioi 0) :=
  sum_integrable (PlaneKernel.integrable x y) (norm_sum x y)

theorem representation (x y : ℝ) : symbol x y = ∫ t in Ioi 0, integrandSum x y t := by
  rw [symbol]
  simp_rw [← integral_eq]
  exact integral_tsum_of_summable_integral_norm (PlaneKernel.integrable x y) (norm_sum x y)

theorem nonnegative {t : ℝ} (p : 0 < t) (x y : ℝ) : 0 ≤ integrandSum x y t := by
  have h (z : ℝ) : 0 ≤ difference t z :=
    sub_nonneg.mpr (minimum (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos p)) z).2
  rw [factorization p]
  exact mul_nonneg (density_nn p) (mul_nonneg (h x) (h y))

theorem pointwise {t : ℝ} (ht : 1 ≤ t) (x y : ℝ) :
    exp (-2*t) * (25/16 * corner x y) ≤ integrandSum x y t := by
  have p : 0 < t := by linarith
  have small : exp (-t) ≤ 3/8 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos t)]
    linarith only [exp_one_gt_d9,exp_le_exp.mpr ht]
  have h := ThetaGap.strong (exp_pos _) small
  have nn (z : ℝ) : 0 ≤ 5/4 * exp (-t) * (1+cos z) :=
    mul_nonneg (by positivity) (by linarith [neg_one_le_cos z])
  have b := mul_le_mul (h x) (h y) (nn y) ((nn x).trans (h x))
  rw [factorization p]
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg ((nn x).trans (h x))
    ((nn y).trans (h y))) (density_lower ht))
  rw [show -2*t = -t + -t by ring,exp_add,corner,difference,difference]
  linarith only [b]

theorem gap (x y : ℝ) : (25/256:ℝ) * corner x y ≤ symbol x y := by
  have p : (1:ℝ)/8 ≤ exp (-2) := by
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  have a := integrable x y
  have r : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] integrandSum x y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact nonnegative ht x y
  rw [representation]
  refine le_trans ?_ (setIntegral_mono_set a nonneg (Eventually.of_forall fun _ h => r h))
  refine le_trans ?_ (setIntegral_mono_on
    ((integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 1).mul_const (25/16 * corner x y))
    (a.mono_set r) measurableSet_Ioi (fun t ht => pointwise (le_of_lt ht) x y))
  rw [integral_mul_const,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0),mul_one]
  linarith only [mul_le_mul_of_nonneg_right p (corner_nn x y)]

end Dipolar.MixedSymbol
