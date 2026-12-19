module

public import Continuum.FrequencyBlocks

/-!
# Breaking ties between overlapping balls
-/

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
open Continuum.FrequencyBlocks (Cells)
namespace Continuum.RadialCells

universe u
variable {E : Type u} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {S : Finset E} {ρ r : ℝ} {a : E}

def rank (S : Finset E) (x : E) : ℕ :=
  if h : x ∈ S then (Fintype.equivFin S ⟨x,h⟩).val else 0

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] in
theorem unique {x y : E} (p : x ∈ S) (q : y ∈ S) (t : rank S x = rank S y) : x = y := by
  rw [rank,rank,dite_eq_left p,dite_eq_left q] at t
  exact congrArg Subtype.val ((Fintype.equivFin S).injective (Fin.ext t))

def cell (S : Finset E) (ρ : ℝ) : Option E → Set E
  | none => (⋃ x ∈ S, closedBall x ρ)ᶜ
  | some x => closedBall x ρ \ ⋃ y ∈ S.filter (fun y => rank S y < rank S x), closedBall y ρ

omit [MeasurableSpace E] [BorelSpace E] in
theorem outside : a ∈ cell S ρ none ↔ ∀ x ∈ S, ρ < dist a x := by
  simp [cell,mem_closedBall]

omit [MeasurableSpace E] [BorelSpace E] in
theorem inside {x : E} : a ∈ cell S ρ (some x) ↔
    dist a x ≤ ρ ∧ ∀ y ∈ S, dist a y ≤ ρ → rank S x ≤ rank S y := by
  simp only [cell,mem_sdiff,mem_iUnion,exists_prop,Finset.mem_filter,mem_closedBall]
  grind

theorem cells (S : Finset E) (ρ : ℝ) : Cells (Finset.insertNone S) (cell S ρ) := by
  constructor
  · rintro (_|x) _
    · exact (S.measurableSet_biUnion (fun _ _ => measurableSet_closedBall)).compl
    exact measurableSet_closedBall.diff (Finset.measurableSet_biUnion _ fun _ _ =>
      measurableSet_closedBall)
  rintro (_|x) i (_|y) j t <;> apply disjoint_left.mpr <;> intro a u v
  · exact t rfl
  · exact ((outside.mp u) y (Finset.some_mem_insertNone.mp j)).not_ge (inside.mp v).1
  · exact ((outside.mp v) x (Finset.some_mem_insertNone.mp i)).not_ge (inside.mp u).1
  have p := Finset.some_mem_insertNone.mp i
  have q := Finset.some_mem_insertNone.mp j
  exact t (congrArg some (unique p q (le_antisymm
    ((inside.mp u).2 y q (inside.mp v).1) ((inside.mp v).2 x p (inside.mp u).1))))

omit [MeasurableSpace E] [BorelSpace E] in
theorem stable (d : ∀ x ∈ S, r < |dist a x - ρ|) :
    ∃ k ∈ Finset.insertNone S, closedBall a r ⊆ cell S ρ k := by
  have e (y) (u : y ∈ closedBall a r) (x) (p : x ∈ S) : dist y x ≤ ρ ↔ dist a x ≤ ρ := by
    have z := (abs_dist_sub_le y a x).trans (mem_closedBall.mp u)
    rcases lt_abs.mp (d x p) with t|t <;> constructor <;> intro <;>
      linarith [(abs_le.mp z).1,(abs_le.mp z).2]
  let D := S.filter fun x => dist a x ≤ ρ
  by_cases h : D.Nonempty
  · obtain ⟨x,p,w⟩ := D.exists_min_image (rank S) h
    obtain ⟨i,j⟩ := Finset.mem_filter.mp p
    refine ⟨some x,Finset.some_mem_insertNone.mpr i,fun y u => inside.mpr
      ⟨(e y u x i).mpr j,fun z v l => w z (Finset.mem_filter.mpr ⟨v,(e y u z v).mp l⟩)⟩⟩
  exact ⟨none,Finset.none_mem_insertNone,fun y u => outside.mpr fun x p =>
    lt_of_not_ge fun t => h ⟨x,Finset.mem_filter.mpr ⟨p,(e y u x p).mp t⟩⟩⟩

end Continuum.RadialCells
