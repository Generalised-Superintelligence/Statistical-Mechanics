module

public import Lattice.WeightLimit

/-!
# Variance after subtracting the thermal bulk term

The exact identity is uniform in the symbol. Convergence of the
squared Fourier coefficients in absolute sum transfers the entire
discrepancy to the limiting symbol, even if many sites lie on a face.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.WeightLimit
namespace Lattice.Surface

variable {d : Type*} [Fintype d]

def excess (a : UnitAddTorus d → ℝ) (A : Finset (d → ℤ)) :=
  varianceTrace (coeff a) A - A.card * bulk a

def average (a : UnitAddTorus d → ℝ) (A : (d → ℝ) → Finset (d → ℤ)) :=
  (∫⁻ θ in unitCell, ENNReal.ofReal (excess a (A θ))).toReal

theorem shift_sum (S : Set (d → ℝ)) (m : MeasurableSet S) (fin : volume S < ⊤)
    (A : (d → ℝ) → Finset (d → ℤ))
    (sample : ∀ θ ∈ unitCell, ∀ i, i ∈ A θ ↔ latticeCast i + θ ∈ S)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) :
    average a A = ∑' h, weight (coeff a) h * volumeLoss S h := by
  have e := averaged_varianceTrace_sub_bulk S m A sample (coeff a) (hermitian a)
    (parseval ha).summable
  have q (θ : d → ℝ) : excess a (A θ) = varianceTrace (coeff a) (A θ) -
      (A θ).card * ((coeff a 0).re - ∑' h, Complex.normSq (coeff a h)) := by
    rw [excess,variance ha,varianceTrace,varianceTrace_sub_bulk_eq_crossings _ _ (hermitian a)
      (parseval ha).summable]
    rfl
  unfold average
  simp_rw [q,varianceTrace]
  rw [e,ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun h => ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Complex.normSq_nonneg _)]
    rfl
  · intro h
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top fin.ne (measure_mono sdiff_subset))

theorem discrepancy (S : Set (d → ℝ)) (m : MeasurableSet S) (fin : volume S < ⊤)
    (A : (d → ℝ) → Finset (d → ℤ))
    (sample : ∀ θ ∈ unitCell, ∀ i, i ∈ A θ ↔ latticeCast i + θ ∈ S)
    {a : UnitAddTorus d → ℝ} (ha : Occupation a) (r : ℝ) (θ : d → ℝ) :
    r * (excess a (A θ) - average a A) =
      ∑' h, weight (coeff a) h * crossingDefect S (A θ) r h := by
  have ws := (parseval ha).summable
  have dom (f : (d → ℤ) → ℝ) (C : ℝ) (b : ∀ h, 0 ≤ f h ∧ f h ≤ C) :
      Summable (fun h => weight (coeff a) h * f h) := by
    refine (ws.mul_right C).of_norm_bounded fun h => ?_
    have p : 0 ≤ weight (coeff a) h := Complex.normSq_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p (b h).1)]
    exact mul_le_mul_of_nonneg_left (b h).2 p
  have sl := dom (volumeLoss S) (volume S).toReal fun h =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono fin.ne (measure_mono sdiff_subset)⟩
  have sc := dom (fun h => (crossings (A θ) h:ℝ)) (A θ).card fun h =>
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Finset.card_filter_le _ _)⟩
  rw [excess,variance ha,shift_sum S m fin A sample ha,← sc.tsum_sub sl,← tsum_mul_left]
  refine tsum_congr fun _ => ?_
  unfold crossingDefect
  ring

theorem replace_symbol (S : ℕ → Set (d → ℝ)) (m : ∀ n, MeasurableSet (S n))
    (fin : ∀ n, volume (S n) < ⊤) (A : ℕ → (d → ℝ) → Finset (d → ℤ))
    (sample : ∀ n θ, θ ∈ unitCell → ∀ i, i ∈ A n θ ↔ latticeCast i + θ ∈ S n)
    {a : ℕ → UnitAddTorus d → ℝ} (ha : ∀ n, Occupation (a n))
    {a₀ : UnitAddTorus d → ℝ} (h₀ : Occupation a₀)
    (lim : ∀ᵐ t, Tendsto (fun n => a n t) atTop (𝓝 (a₀ t)))
    (r : ℕ → ℝ) (θ : ℕ → d → ℝ) {C : ℝ}
    (bound : ∀ n h, |crossingDefect (S n) (A n (θ n)) (r n) h| ≤ C) :
    Tendsto (fun n => r n * (excess (a n) (A n (θ n)) - average (a n) (A n)) -
      r n * (excess a₀ (A n (θ n)) - average a₀ (A n))) atTop (𝓝 0) := by
  simp_rw [fun n => discrepancy (S n) (m n) (fin n) (A n) (sample n) (ha n) (r n) (θ n),
    fun n => discrepancy (S n) (m n) (fin n) (A n) (sample n) h₀ (r n) (θ n)]
  exact against_bounded (fun n => (parseval (ha n)).summable) (parseval h₀).summable
    (weights ha h₀ lim) bound

end Lattice.Surface
