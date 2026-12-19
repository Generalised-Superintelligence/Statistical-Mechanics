module

public import Continuum.LocalPacking
public import Continuum.RadialCells
public import Continuum.Exceptional

/-!
# A bounded number of bad radii at each point
-/

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
open Continuum.Exceptional (Grid good)
open Continuum.LocalPacking (Apart)
namespace Continuum.ShiftedRadii

universe u
variable {E : Type u} [NormedAddCommGroup E]
  {S : Finset E} {L r : ℝ} {m N j : ℕ} {a : E}

def radius (L r : ℝ) (j : ℕ) := L + 4*(j:ℝ)*r

def bad (S : Finset E) (L r : ℝ) (N : ℕ) (a : E) :=
  (Finset.range N).filter fun j => ∃ x ∈ S, |dist a x - radius L r j| ≤ r

structure Parameters (S : Finset E) (L r : ℝ) (m N : ℕ) : Prop where
  pos : 0 < r
  enough : m < N
  coarse : 4*(N:ℝ)*r ≤ L
  count : ∀ a, (S.filter (fun x => dist a x ≤ 3*L)).card ≤ m

theorem Parameters.large (h : Parameters S L r m N) : r ≤ L := by
  have q : (1:ℝ) ≤ N := by exact_mod_cast Nat.zero_lt_of_lt h.enough
  nlinarith [h.coarse,h.pos]

theorem Parameters.range (h : Parameters S L r m N) (p : j ∈ Finset.range N) :
    L ≤ radius L r j ∧ radius L r j ≤ 2*L := by
  have u : (j:ℝ) < N := by exact_mod_cast Finset.mem_range.mp p
  unfold radius
  constructor
  · exact le_add_of_nonneg_right (by have := h.pos; positivity)
  nlinarith [h.coarse,h.pos]

theorem Parameters.excluded (h : Parameters S L r m N) (a : E) : (bad S L r N a).card ≤ m := by
  have w (i) (u : i ∈ bad S L r N a) := (Finset.mem_filter.mp u).2
  choose! c hc hd using w
  refine (Finset.card_le_card_of_injOn c ?_ ?_).trans (h.count a)
  · intro i p
    exact Finset.mem_filter.mpr ⟨hc i p,by
      linarith [h.large,(h.range (Finset.mem_filter.mp p).1).2,(abs_le.mp (hd i p)).2]⟩
  intro i p j q e
  have t := hd i p
  rw [e] at t
  obtain ⟨b,d⟩ := abs_le.mp t
  obtain ⟨v,u⟩ := abs_le.mp (hd j q)
  unfold radius at b d v u
  rcases lt_trichotomy i j with l|l|l
  · have o : (i:ℝ)+1 ≤ j := by exact_mod_cast l
    nlinarith [h.pos]
  · exact l
  have o : (j:ℝ)+1 ≤ i := by exact_mod_cast l
  nlinarith [h.pos]

def grid (h : Parameters S L r m N) : Grid E where
  shifts := Finset.range N
  bad := bad S L r N
  count := m
  bound := h.excluded
  many := by simpa only [Finset.card_range] using h.enough

theorem good_cell (h : Parameters S L r m N) (u : good (grid h) j a) :
    ∃ k ∈ Finset.insertNone S, closedBall a r ⊆ RadialCells.cell S (radius L r j) k := by
  apply RadialCells.stable
  intro x i
  exact lt_of_not_ge fun t => u.2 (Finset.mem_filter.mpr ⟨u.1,x,i,t⟩)

end Continuum.ShiftedRadii
