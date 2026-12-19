module

public import Dipolar.FilterAverage

/-!
# Passing to the full spin-weighted heat kernel

The square of the one-dimensional Gaussian sum dominates all finite
products, uniformly in the two angles. For a fixed positive heat time
the two-dimensional series is absolutely summable.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology
open Dipolar.Torus Dipolar.Stationary Dipolar.SpectralLaw Dipolar.PositiveFilters
open Dipolar.HeatPolynomial Dipolar.FilterAverage Dipolar.GaussianTheta Dipolar.GaussianProduct
open Dipolar.PlaneKernel (Site radiusSq)

namespace Dipolar.HeatAverage

def term (s : ℝ) (a : Site) (t : Space) :=
  exp (-(radiusSq a * s)) * SpectralGap.product a t
def full (s : ℝ) (t : Space) := ∑' a, term s a t
def coefficient (ν : ProbabilityMeasure Space) (a : Site) :=
  ∫ t, SpectralGap.product a t ∂(ν : Measure Space)
def average (ν : ProbabilityMeasure Space) (s : ℝ) :=
  ∑' a, exp (-(radiusSq a * s)) * coefficient ν a

theorem kernel_sum {s : ℝ} (hs : 0 < s) : Summable fun a => exp (-(radiusSq a * s)) := by
  have e (a : Site) : exp (-(radiusSq a * s)) =
      gaussian (exp (-s)) a.1 * gaussian (exp (-s)) a.2 := by
    rw [radiusSq,add_mul,neg_add,exp_add,MixedSymbol.gaussian_exp,MixedSymbol.gaussian_exp]
  have b := gaussian_sum (exp_pos (-s)) (exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  have z : 0 ≤ gaussian (exp (-s)) := fun i => pow_nonneg (exp_pos _).le _
  simp_rw [e]
  exact b.mul_of_nonneg b z z

theorem int_product (ν : ProbabilityMeasure Space) (a : Site) :
    Integrable (SpectralGap.product a) (ν : Measure Space) := by
  unfold SpectralGap.product
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  fun_prop

theorem coefficient_bound (ν : ProbabilityMeasure Space) (a : Site) : ‖coefficient ν a‖ ≤ 4 := by
  simpa [coefficient] using norm_integral_le_of_norm_le_const (μ := (ν : Measure Space))
    (f := SpectralGap.product a) (Eventually.of_forall (SpectralGap.product_bound a))

theorem mean_eq (ν : ProbabilityMeasure Space) {s : ℝ} (hs : 0 < s) :
    (∫ t, full s t ∂(ν : Measure Space)) = average ν s := by
  have i (a : Site) : Integrable (term s a) (ν : Measure Space) :=
    (int_product ν a).const_mul _
  have r : Summable (fun a => ∫ t, ‖term s a t‖ ∂(ν : Measure Space)) := by
    apply ((kernel_sum hs).mul_right 4).of_nonneg_of_le (fun _ =>
      integral_nonneg (fun _ => norm_nonneg _))
    intro a
    refine le_trans (integral_mono (i a).norm (integrable_const (exp (-(radiusSq a * s))*4))
      (fun t => ?_)) (by simp)
    rw [term,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (SpectralGap.product_bound _ _) (exp_pos _).le
  rw [show (∫ t, full s t ∂(ν : Measure Space)) = _ from
    (integral_tsum_of_summable_integral_norm i r).symm]
  simp only [term,integral_const_mul,average,coefficient]

theorem full_eq {s : ℝ} (hs : 0 < s) (t : Space) {x y : ℝ}
    (u : ∀ i j : ℤ, mode (i,j) t = cos (i*x+j*y)) :
    full s t = MixedSymbol.difference s x * MixedSymbol.difference s y := by
  have a := MixedSymbol.diff_series hs x
  have b := MixedSymbol.diff_series hs y
  rw [← a.tsum_eq,← b.tsum_eq,tsum_mul_tsum_of_summable_norm a.summable.norm b.summable.norm]
  refine tsum_congr fun k => ?_
  simp only [term,SpectralGap.product,SpectralGap.sign_eq,u,Int.cast_zero,
    zero_mul,add_zero,zero_add,PlaneKernel.delta,MixedSymbol.gaussian_exp]
  rw [radiusSq,add_mul,neg_add,exp_add]
  ring

theorem converges {s : ℝ} (hs : 0 < s) (t : Space) :
    Tendsto (fun n => approx (exp (-s)) n t) atTop (𝓝 (full s t)) := by
  have p := exp_pos (-s)
  have lt := exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have h (z : ℝ) : Tendsto (fun n => stage (exp (-s)) (n+1) z - stage (exp (-s)) (n+1) π)
      atTop (𝓝 (MixedSymbol.difference s z)) :=
    ((GaussianTheta.converges p lt z).sub (GaussianTheta.converges p lt π)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨x,y,u⟩ := angles t
  rw [full_eq hs t u]
  simp only [approx,X,Corners.east,Corners.north,u,Int.cast_zero,Int.cast_one,zero_mul,one_mul,
    zero_add,add_zero,reduced_eq p lt]
  exact (h x).mul (h y)

theorem integrated_limit (ν : ProbabilityMeasure Space) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => ∫ t, approx (exp (-s)) n t ∂(ν : Measure Space))
      atTop (𝓝 (average ν s)) := by
  rw [← mean_eq ν hs]
  exact tendsto_integral_of_dominated_convergence
    (fun _ => (2 * ∑' k, gaussian (exp (-s)) k)^2)
    (fun n => (approx_continuous (exp_pos _) n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (approx_bound (exp_pos _)
      (exp_lt_one_iff.mpr (neg_neg_of_pos hs)) n)) (Eventually.of_forall (converges hs))

theorem lower {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}
    (inv : Invariant μ) (p : Represents (pair μ) ν) {s d : ℝ} (hs : 0 < s)
    (hd : 0 ≤ d) (h : ∀ n, d ≤ base (exp (-s)) n / coeff (exp (-s)) (n+1) 0) :
    d^2 * slack μ + MixedSymbol.difference s (π/2) ^ 2 * bias μ ≤ average ν s := by
  have q := exp_pos (-s)
  have lt := exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have limit : Tendsto (mid (exp (-s))) atTop (𝓝 (MixedSymbol.difference s (π/2))) :=
    ((GaussianTheta.converges q lt (π/2)).sub (GaussianTheta.converges q lt π)).comp
      (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add ((limit.pow 2).mul_const _)) (integrated_limit ν hs)
    (Eventually.of_forall fun n => FilterAverage.finite inv p q lt hd n (h n))

end Dipolar.HeatAverage
