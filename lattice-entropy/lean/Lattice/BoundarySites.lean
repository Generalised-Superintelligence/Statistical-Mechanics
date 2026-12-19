module

public import Lattice.Amplification

/-!
# Displacement estimates from a single count of unstable sites

Two lattice shifts can disagree only at cells meeting the boundary.
An upper bound on the number of sites that change, independent of the
displacement, bounds the deviation from the continuum loss at every
displacement. Averaging uses the actual lattice samples.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open Lattice.Crystal Lattice.Sampling Lattice.Amplification
namespace Lattice.BoundarySites

variable {ι : Type*} [Fintype ι] {α : Type*} {l : Filter α}

/-- All displacements share the same bound. The selected sample B may
also use a special convention at boundary sites. -/
theorem displacement_bound (S : Set (ι → ℝ)) (hS : MeasurableSet S)
    (A : (ι → ℝ) → Finset (ι → ℤ))
    (sample : ∀ θ ∈ unitCell, ∀ n, n ∈ A θ ↔ latticeCast n + θ ∈ S)
    (B : Finset (ι → ℤ)) (D : ℕ)
    (change : ∀ θ ∈ unitCell, (B \ A θ).card + (A θ \ B).card ≤ D) (h : ι → ℤ) :
    |(crossings B h : ℝ) - volumeLoss S h| ≤ D := by
  have cell : volume (unitCell : Set (ι → ℝ)) = 1 := by
    simp [unitCell, volume_pi, Measure.pi_pi]
  have hm : MeasurableSet (unitCell : Set (ι → ℝ)) :=
    .pi Set.countable_univ fun _ _ => measurableSet_Ico
  let N := crossings B h
  let V := volume (S \ (fun x => latticeCast h + x) ⁻¹' S)
  have high : V ≤ ((N + D : ℕ) : ENNReal) := by
    unfold V
    rw [← finiteCrossings_integral S hS A sample h]
    calc
      _ ≤ ∫⁻ _θ in (unitCell : Set (ι → ℝ)), ((N + D : ℕ) : ENNReal) := by
        apply setLIntegral_mono' hm
        intro θ hθ
        exact Nat.cast_le.mpr (by have := crossings_change (A θ) B h
                                  have := change θ hθ
                                  unfold N
                                  omega)
      _ = _ := by rw [setLIntegral_const,cell,mul_one]
  have low : ((N - D : ℕ) : ENNReal) ≤ V := by
    unfold V
    rw [← finiteCrossings_integral S hS A sample h]
    calc
      _ = ∫⁻ _θ in (unitCell : Set (ι → ℝ)), ((N - D : ℕ) : ENNReal) := by
        rw [setLIntegral_const,cell,mul_one]
      _ ≤ _ := by
        apply setLIntegral_mono' hm
        intro θ hθ
        exact Nat.cast_le.mpr (by have := crossings_change B (A θ) h
                                  have := change θ hθ
                                  unfold N
                                  omega)
  have hi := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) high
  have lo := ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) high) low
  rw [ENNReal.toReal_natCast,Nat.cast_add] at hi
  rw [ENNReal.toReal_natCast] at lo
  have aux : (N : ℝ) ≤ ((N - D : ℕ) : ℝ) + D := by exact_mod_cast (show N ≤ N-D+D by omega)
  change |(N : ℝ) - V.toReal| ≤ D
  rw [abs_le]
  constructor <;> linarith

/-- The variance test with a bound on unstable sites instead of a bound on every displacement. -/
theorem boundary_criterion
    (S : α → Set (ι → ℝ)) (hS : ∀ n, MeasurableSet (S n))
    (finiteVolume : ∀ n, volume (S n) < ⊤)
    (A : α → (ι → ℝ) → Finset (ι → ℤ))
    (sample : ∀ n θ, θ ∈ unitCell → ∀ h, h ∈ A n θ ↔ latticeCast h + θ ∈ S n)
    (p : (ι → ℤ) → ℂ) (sym : ∀ h, p (-h) = star (p h))
    (sq : Summable (weight p)) (proj : (∑' h, weight p h) = (p 0).re)
    (r : α → ℝ) (hr : ∀ n, 0 ≤ r n) (θ : α → ι → ℝ)
    (V : (ι → ℤ) → ℝ) {C : ℝ}
    (D : α → ℕ) (size : ∀ n, r n * D n ≤ C)
    (change : ∀ n φ, φ ∈ unitCell →
      (A n (θ n) \ A n φ).card + (A n φ \ A n (θ n)).card ≤ D n)
    (ray : ∀ h, ∀ m : ℕ, 0 < m →
      Tendsto (fun n => r n * volumeLoss (S n) (m • h)) l (𝓝 ((m : ℝ) * V h))) :
    Tendsto (fun n => r n * (varianceTrace p (A n (θ n)) - shiftMean p (A n))) l (𝓝 0) ↔
      ∀ h, weight p h ≠ 0 → Tendsto (fun n =>
        r n * (crossings (A n (θ n)) h : ℝ)) l (𝓝 (V h)) := by
  apply variance_criterion S hS finiteVolume A sample p sym sq proj r hr θ V (C := C) _ ray
  intro n h
  rw [crossingDefect, abs_mul,abs_of_nonneg (hr n)]
  exact (mul_le_mul_of_nonneg_left
    (displacement_bound _ (hS n) _ (sample n) _ _ (change n) h) (hr n)).trans (size n)

end Lattice.BoundarySites
