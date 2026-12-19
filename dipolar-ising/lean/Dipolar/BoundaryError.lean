module

public import Dipolar.OpenHamiltonian

/-!
# A vanishing boundary error uniform over all spin arrays

The estimate applies with a different configuration and a different
origin at every size. The square need not be compatible with any
candidate period.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.OpenPairs Dipolar.OpenHamiltonian
open Dipolar.TiledSquare Dipolar.PlaneEnergy

namespace Dipolar.BoundaryError

def error (J : ℝ) (n : ℕ) := (∑' a, ‖coupling J a‖ * missing n a) / 2
def LowerBound (J B m : ℝ) :=
  ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ → m ≤ energy μ J B

theorem nonnegative (J : ℝ) (n : ℕ) : 0 ≤ error J n :=
  div_nonneg (tsum_nonneg fun a => mul_nonneg (norm_nonneg _) (bounds n a).1) (by norm_num)

theorem envelope (J : ℝ) (n : ℕ) (a : Site) :
    ‖‖coupling J a‖ * missing n a‖ ≤ ‖coupling J a‖ := by
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (bounds n a).1)]
  exact mul_le_of_le_one_right (norm_nonneg _) (bounds n a).2

theorem tends_to_zero (J : ℝ) : Tendsto (error J) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun n a => ‖coupling J a‖ * missing n a)
    (g := fun _ => (0:ℝ)) (coupling_sum J).norm
    (fun a => by simpa using (vanishes a).const_mul ‖coupling J a‖)
    (Eventually.of_forall fun n a => envelope J n a)
  unfold error
  simpa only [tsum_zero,zero_div] using h.div_const 2

theorem uniform (J B : ℝ) (n : ℕ) (x : Config) :
    |energy (law n x) J B - density n x J B| ≤ error J n := by
  have c := SpectralGap.bound_one (correlation (invariant n x))
  have t := weighted (coupling_sum J) c
  have r := weighted (coupling_sum J) (OpenPairs.bounded n x)
  have e : Summable (fun a => ‖coupling J a‖ * missing n a) :=
    (coupling_sum J).norm.of_norm_bounded (envelope J n)
  rw [series (invariant n x),open_series,mean_eq,sub_sub_sub_cancel_right,← sub_div,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),← t.tsum_sub r,← Real.norm_eq_abs,error]
  refine div_le_div_of_nonneg_right ((norm_tsum_le_tsum_norm (t.sub r).norm).trans
    ((t.sub r).norm.tsum_le_tsum ?_ e)) (by norm_num)
  intro a
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (boundary n x a) (norm_nonneg _)

theorem ceiling (J B : ℝ) (n : ℕ) (x : Config) :
    density n x J B ≤ (∑' a, ‖coupling J a‖) / 2 + |B| := by
  have e : (∑' a, coupling J a * openPair n x a) ≤ ∑' a, ‖coupling J a‖ := by
    apply (weighted (coupling_sum J) (OpenPairs.bounded n x)).tsum_le_tsum _ (coupling_sum J).norm
    intro a
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (OpenPairs.bounded n x a)
  have w := neg_le_abs (B * sampleMean n x)
  rw [abs_mul] at w
  rw [open_series]
  linarith only [e,w,mul_le_of_le_one_right (abs_nonneg B) (spin_sum n x)]

variable {J B m : ℝ}

theorem finite_lower (low : LowerBound J B m) (n : ℕ) (x : Config) :
    m - error J n ≤ density n x J B := by
  linarith only [low _ (probability n x) (invariant n x),
    (abs_sub_le_iff.mp (uniform J B n x)).1]

theorem arbitrary (low : LowerBound J B m) (X : ℕ → Config) :
    m ≤ liminf (fun n => density n (X n) J B) atTop := by
  have h : Tendsto (fun n => m - error J n) atTop (𝓝 m) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := m)).sub (tends_to_zero J)
  rw [← h.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => finite_lower low n (X n))
    h.isBoundedUnder_ge (isCoboundedUnder_ge_of_le _ fun n => ceiling J B n (X n))

end Dipolar.BoundaryError
