module

public import Lattice.Gram

/-!
# Controlling all displacements while the temperature changes

Pointwise convergence of the hopping coefficients alone can lose
mass at infinity. Parseval also gives convergence of their total
squared mass. The discrete Scheffé argument then controls the sum
against any uniformly bounded family of crossing discrepancies.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Set UnitAddTorus Filter Topology
open Lattice.Crystal Lattice.Symbol Lattice.Sampling Lattice.Gram
namespace Lattice.WeightLimit

section Discrete

variable {I α : Type*} {l : Filter α} {w : α → I → ℝ} {w₀ : I → ℝ}

theorem scheffe (nw : ∀ n i, 0 ≤ w n i) (n₀ : ∀ i, 0 ≤ w₀ i)
    (sw : ∀ n, Summable (w n)) (s₀ : Summable w₀)
    (point : ∀ i, Tendsto (fun n => w n i) l (𝓝 (w₀ i)))
    (total : Tendsto (fun n => ∑' i, w n i) l (𝓝 (∑' i, w₀ i))) :
    Tendsto (fun n => ∑' i, |w n i - w₀ i|) l (𝓝 0) := by
  let v := fun n i => min (w n i) (w₀ i)
  have maj (n : α) (i : I) : ‖v n i‖ ≤ w₀ i := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (nw n i) (n₀ i))]
    exact min_le_right _ _
  have lim : Tendsto (fun n => ∑' i, v n i) l (𝓝 (∑' i, w₀ i)) := by
    refine tendsto_tsum_of_dominated_convergence s₀ (fun i => ?_) (Eventually.of_forall maj)
    simpa only [v,min_self] using (point i).min (tendsto_const_nhds (x := w₀ i))
  have e (n : α) : (∑' i, |w n i - w₀ i|) =
      (∑' i, w n i) + (∑' i, w₀ i) - 2 * ∑' i, v n i := by
    have s := s₀.of_norm_bounded (maj n)
    rw [← (sw n).tsum_add s₀,← tsum_mul_left,← ((sw n).add s₀).tsum_sub (s.mul_left 2)]
    refine tsum_congr fun i => ?_
    simp only [v]
    rcases le_total (w n i) (w₀ i) with a|b
    · rw [min_eq_left a,abs_of_nonpos (sub_nonpos.mpr a)]
      ring
    · rw [min_eq_right b,abs_of_nonneg (sub_nonneg.mpr b)]
      ring
  simp_rw [e]
  simpa only [two_mul,sub_self] using
    (total.add (tendsto_const_nhds (x := ∑' i, w₀ i))).sub (lim.const_mul 2)

theorem against_bounded (sw : ∀ n, Summable (w n)) (s₀ : Summable w₀)
    (lim : Tendsto (fun n => ∑' i, |w n i - w₀ i|) l (𝓝 0))
    {b : α → I → ℝ} {C : ℝ} (bound : ∀ n i, |b n i| ≤ C) :
    Tendsto (fun n => (∑' i, w n i * b n i) - ∑' i, w₀ i * b n i) l (𝓝 0) := by
  have sum (f : I → ℝ) (sf : Summable f) (n : α) : Summable (fun i => f i * b n i) := by
    refine (sf.abs.mul_right C).of_norm_bounded fun i => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (bound n i) (abs_nonneg _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have q := lim.mul_const C
  rw [zero_mul] at q
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ q
  intro n
  rw [← (sum _ (sw n) n).tsum_sub (sum _ s₀ n),← tsum_mul_right]
  have s := ((sum _ (sw n) n).sub (sum _ s₀ n)).norm
  refine (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum ?_ (((sw n).sub s₀).abs.mul_right C))
  intro i
  rw [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (bound n i) (abs_nonneg _)

end Discrete

variable {d : Type*} [Fintype d] {a : ℕ → UnitAddTorus d → ℝ} {a₀ : UnitAddTorus d → ℝ}

theorem coefficient (ha : ∀ n, Occupation (a n))
    (lim : ∀ᵐ t, Tendsto (fun n => a n t) atTop (𝓝 (a₀ t))) (i : d → ℤ) :
    Tendsto (fun n => coeff (a n) i) atTop (𝓝 (coeff a₀ i)) := by
  unfold coeff mFourierCoeff
  simp only [smul_eq_mul]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (integrable_entry (ha n) i).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    refine ae_of_all _ fun t => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((ha n).bounds t).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((ha n).bounds t).2).trans (bounded _ _)
  · filter_upwards [lim] with t ht
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)

theorem total_mass (ha : ∀ n, Occupation (a n)) (h₀ : Occupation a₀)
    (lim : ∀ᵐ t, Tendsto (fun n => a n t) atTop (𝓝 (a₀ t))) :
    Tendsto (fun n => ∑' i, weight (coeff (a n)) i) atTop (𝓝 (∑' i, weight (coeff a₀) i)) := by
  simp_rw [fun n => (parseval (ha n)).tsum_eq,(parseval h₀).tsum_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (ha n).square.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ ((ha n).bounds t).1 ((ha n).bounds t).2
  · exact lim.mono fun _ ht => ht.pow 2

theorem weights (ha : ∀ n, Occupation (a n)) (h₀ : Occupation a₀)
    (lim : ∀ᵐ t, Tendsto (fun n => a n t) atTop (𝓝 (a₀ t))) :
    Tendsto (fun n => ∑' i, |weight (coeff (a n)) i - weight (coeff a₀) i|) atTop (𝓝 0) := by
  refine scheffe (fun _ _ => Complex.normSq_nonneg _) (fun _ => Complex.normSq_nonneg _)
    (fun n => (parseval (ha n)).summable) (parseval h₀).summable ?_ (total_mass ha h₀ lim)
  intro i
  simp only [weight,Complex.normSq_eq_norm_sq]
  exact (coefficient ha lim i).norm.pow 2

end Lattice.WeightLimit
