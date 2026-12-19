module

public import Dipolar.BoundaryError

/-!
# Open squares under a stationary law

At each displacement the open sum misses exactly the same fraction
of translated pairs as in the periodization estimate. In particular
the expected density converges to the stationary energy, with an error
that is independent of the law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.OpenPairs Dipolar.TiledSquare
open Dipolar.OpenHamiltonian Dipolar.BoundaryError Dipolar.PlaneEnergy
open Dipolar.SpectralDensity Dipolar.SpectralLaw

namespace Dipolar.MeanSquare

variable {μ : Measure Config} [IsProbabilityMeasure μ]

@[fun_prop] theorem continuous_mean (n : ℕ) : Continuous (sampleMean n) := by
  unfold sampleMean; fun_prop

@[fun_prop] theorem continuous_density (n : ℕ) (J B : ℝ) :
    Continuous (fun x => density n x J B) := by
  unfold density hamiltonian
  fun_prop

theorem mean_spin (inv : Invariant μ) (n : ℕ) : (∫ x, sampleMean n x ∂μ) = magnetization μ := by
  unfold sampleMean
  rw [integral_div,integral_finsetSum _ (fun _ _ => spin_int _)]
  simp_rw [translate inv]
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (area_pos n).ne'

theorem mean_pair (inv : Invariant μ) (n : ℕ) (a : Site) :
    (∫ x, openPair n x a ∂μ) = (1 - missing n a) * pair μ a := by
  have r (i : Site) :
      Integrable (fun x => if a+i ∈ box n then spin i x * spin (a+i) x else 0) μ := by
    by_cases e : a+i ∈ box n
    · simp only [e,ite_true]; exact pair_int _ _
    · simp [e]
  have e (i : Site) :
      (∫ x, (if a+i ∈ box n then spin i x * spin (a+i) x else 0) ∂μ) =
      if a+i ∈ box n then pair μ a else 0 := by
    by_cases h : a+i ∈ box n
    · simp only [h,ite_true,centered inv,add_sub_cancel_right]
    · simp [h]
  unfold openPair
  rw [integral_div,integral_finsetSum _ (fun i _ => r i)]
  simp_rw [e]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,missing,sub_sub_cancel,pairs]
  ring

theorem mean_series (inv : Invariant μ) (J B : ℝ) (n : ℕ) :
    (∫ x, density n x J B ∂μ) =
      (∑' a, coupling J a * ((1 - missing n a) * pair μ a)) / 2 - B * magnetization μ := by
  let f := fun a x => coupling J a * openPair n x a
  have i (a : Site) : Integrable (f a) μ :=
    (Corners.integrable (continuous_openPair n a)).const_mul _
  have r : Summable (fun a => ∫ x, ‖f a x‖ ∂μ) := by
    refine (coupling_sum J).norm.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun a => ?_
    refine le_trans (integral_mono (i a).norm (integrable_const ‖coupling J a‖)
      (fun x => ?_)) (by simp)
    unfold f
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (OpenPairs.bounded n x a)
  have t : Integrable (fun x => (∑' a, f a x) / 2) μ :=
    (PlaneKernel.sum_integrable i r).div_const _
  simp_rw [open_series]
  change (∫ x, (∑' a, f a x) / 2 - B * sampleMean n x ∂μ) = _
  rw [integral_sub t ((Corners.integrable (continuous_mean n)).const_mul B),integral_div,
    integral_const_mul,mean_spin inv,← integral_tsum_of_summable_integral_norm i r]
  simp_rw [f,integral_const_mul,mean_pair inv]

theorem bound (inv : Invariant μ) (J B : ℝ) (n : ℕ) :
    |(∫ x, density n x J B ∂μ) - energy μ J B| ≤ error J n := by
  have c := SpectralGap.bound_one (correlation inv)
  have r (a : Site) : ‖(1 - missing n a) * pair μ a‖ ≤ 1 := by
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (bounds n a).2)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (bounds n a).2) (c a)).trans
      (sub_le_self _ (bounds n a).1)
  have u := weighted (coupling_sum J) r
  have v := weighted (coupling_sum J) c
  have e : Summable (fun a => ‖coupling J a‖ * missing n a) :=
    (coupling_sum J).norm.of_norm_bounded (envelope J n)
  rw [mean_series inv,series inv,sub_sub_sub_cancel_right,← sub_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2),← u.tsum_sub v,← Real.norm_eq_abs,error]
  refine div_le_div_of_nonneg_right ((norm_tsum_le_tsum_norm (u.sub v).norm).trans
    ((u.sub v).norm.tsum_le_tsum ?_ e)) (by norm_num)
  intro a
  rw [← mul_sub,sub_mul,one_mul,sub_right_comm,sub_self,zero_sub,norm_mul,norm_neg,
    norm_mul,Real.norm_of_nonneg (bounds n a).1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (bounds n a).1 (c a)) (norm_nonneg _)

theorem converges (inv : Invariant μ) (J B : ℝ) :
    Tendsto (fun n => ∫ x, density n x J B ∂μ) atTop (𝓝 (energy μ J B)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact bound inv J B n)
    (tends_to_zero J)

end Dipolar.MeanSquare
