module

public import Lattice.BadGridAverage

@[expose] public section

noncomputable section
open scoped Classical ENNReal BigOperators
open Set MeasureTheory

namespace Lattice.BadGrid

def good (F : Set ℝ) (k : ℕ) (θ : ℝ) (a : ℕ) : Prop := ∀ j : ℕ, j ≤ 2 →
  ((((3 * a : ℕ) : ℝ) + j + θ) / ((3 * k : ℕ) : ℝ)) ∉ F

def goodBlocks (F : Set ℝ) (k : ℕ) (θ : ℝ) : Finset ℕ := (Finset.range k).filter (good F k θ)

def badBlocks (F : Set ℝ) (k : ℕ) (θ : ℝ) : Finset ℕ := (Finset.range k).filter (fun a ↦ ¬good F k θ a)

theorem badBlocks_card_le (F : Set ℝ) (k : ℕ) (θ : ℝ) :
    (badBlocks F k θ).card ≤ (badSites F (3*k) θ).card := by
  have hbad (a : ℕ) (ha : a ∈ badBlocks F k θ) : ∃ j : ℕ, j ≤ 2 ∧
      ((((3 * a : ℕ) : ℝ) + j + θ) / ((3 * k : ℕ) : ℝ)) ∈ F := by
    have hh := (Finset.mem_filter.mp ha).2
    unfold good at hh
    push Not at hh
    exact hh
  let f (a : ℕ) := 3*a + if ha : a ∈ badBlocks F k θ then (hbad a ha).choose else 0
  apply Finset.card_le_card_of_injOn f
  · intro a ha
    change a ∈ badBlocks F k θ at ha
    have hr := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    obtain ⟨hj, hf⟩ := (hbad a ha).choose_spec
    change f a ∈ badSites F (3*k) θ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · simp only [f, dite_eq_left ha]
      omega
    · simp only [f, dite_eq_left ha, Nat.cast_add]
      exact hf
  · intro a ha b hb he
    change a ∈ badBlocks F k θ at ha
    change b ∈ badBlocks F k θ at hb
    have ha' := (hbad a ha).choose_spec.1
    have hb' := (hbad b hb).choose_spec.1
    simp only [f, dite_eq_left ha, dite_eq_left hb] at he
    omega

/-- A shift with at most half as many hits as triples leaves at least half
the triples available. -/
theorem goodBlocks_large (F : Set ℝ) (k : ℕ) (θ : ℝ)
    (h : 2 * (badSites F (3*k) θ).card ≤ k) : k ≤ 2 * (goodBlocks F k θ).card := by
  have h₁ := badBlocks_card_le F k θ
  have h₂ : (goodBlocks F k θ).card + (badBlocks F k θ).card = k := by
    unfold goodBlocks badBlocks
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  omega

/-- Select a grid of arbitrarily large integer refinement, and a positive
density of disjoint triples of grid locations away from a small measurable
forbidden set. All locations are strictly between zero and one. -/
theorem free_grid_with_shift (F : Set ℝ) (hF : MeasurableSet F)
    (hsmall : volume F ≤ ENNReal.ofReal (1 / 100 : ℝ)) (K : ℕ) :
    ∃ M : ℕ, K < M ∧ ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ S : Finset ℤ,
      M ≤ 10 * S.card ∧
      (∀ i ∈ S, ∀ j : ℕ, j ≤ 2 →
        let x := ((i : ℝ) + j + θ) / (M : ℝ)
        x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ∉ F) ∧
      (∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → 3 ≤ |i - i'|) := by
  let k := K + 1
  have hk : 0 < k := by dsimp [k]; omega
  obtain ⟨θ, hθ, hcount⟩ := exists_small_shift F hF hsmall hk
  let S := (goodBlocks F k θ).image (fun a ↦ ((3*a : ℕ) : ℤ))
  have hS : S.card = (goodBlocks F k θ).card := by
    apply Finset.card_image_of_injective
    intro a b h
    change ((3*a : ℕ) : ℤ) = ((3*b : ℕ) : ℤ) at h
    have he : 3*a = 3*b := by exact_mod_cast h
    omega
  have hlarge := goodBlocks_large F k θ hcount
  refine ⟨3*k, by dsimp [k]; omega, θ, hθ, S, by omega, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨har, hag⟩ := Finset.mem_filter.mp ha
    have hlt : a < k := Finset.mem_range.mp har
    have hpos : 0 < ((3*k : ℕ) : ℝ) := by exact_mod_cast (show 0 < 3*k from by omega)
    have hn : (((3*a : ℕ) : ℝ) + (j:ℝ) + 1) ≤ ((3*k : ℕ) : ℝ) := by
      exact_mod_cast (show 3*a+j+1 ≤ 3*k from by omega)
    have hg := hag j hj
    change ((((3*a : ℕ) : ℤ) : ℝ) + j + θ) / ((3*k : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ _
    push_cast at hpos hn hg ⊢
    refine ⟨⟨div_pos (by positivity [hθ.1]) hpos, ?_⟩, ?_⟩
    · apply (div_lt_iff₀ hpos).mpr
      linarith [hθ.2]
    · exact hg
  · intro i hi i' hi' hneq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi'
    push_cast at hneq ⊢
    by_cases h : (a : ℤ) ≤ (b : ℤ)
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega

theorem free_grid (F : Set ℝ) (hF : MeasurableSet F)
    (hsmall : volume F ≤ ENNReal.ofReal (1 / 100 : ℝ)) (K : ℕ) :
    ∃ M : ℕ, K < M ∧ ∃ θ : ℝ, ∃ S : Finset ℤ,
      M ≤ 10 * S.card ∧
      (∀ i ∈ S, ∀ j : ℕ, j ≤ 2 →
        let x := ((i : ℝ) + j + θ) / (M : ℝ)
        x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ∉ F) ∧
      (∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → 3 ≤ |i - i'|) := by
  obtain ⟨M, hM, θ, _, S, hs, hg, hd⟩ := free_grid_with_shift F hF hsmall K
  exact ⟨M, hM, θ, S, hs, hg, hd⟩

end Lattice.BadGrid
