module

public import Lattice.RootTypical

/-!
# Exact conditional increment on a partially occupied tangent layer
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
open Lattice.RootBorel Lattice.RootBits
open scoped Pointwise
open Lattice.RootSelect Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ShiftTrace (cell_measurable sites_integrable cell_const)
open Lattice.RootMix
open Lattice.RootAverage
open Lattice.RootLimit
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.PlaneLimit Lattice.Atoms
open Lattice.RootNormal
open Lattice.RootPlane
open Lattice.RootMark
open Lattice.RootSide
open Lattice.RootProfile
open Lattice.RootTypical
namespace Lattice.RootIdentity

variable {d : Type*} [Fintype d] [LinearOrder d]
  {q : Finset (d → ℤ) → ℝ} (r : Rule q)
variable {φ : Height d} {A B V : Set (d → ℤ)}

def Split (φ : Height d) (A : Set (d → ℤ)) :=
  ∃ i, φ i = 0 ∧ ¬ (i ∈ A ↔ 0 ∈ A)

/-- Excess relative to the complete strict past, with lexicographic ties. -/
def increment (φ : Height d) (A : Set (d → ℤ)) :=
  if 0 ∈ A then r.γ (lower φ ∩ A) - r.γ (lower φ) else 0

omit [Fintype d] in
theorem below {i : d → ℤ} (h : i ∈ lower φ) : φ i ≤ 0 := by
  simpa using TiedLayer.le_height (φ := φ) (x := 0) (y := i) h

omit [Fintype d] in
theorem strict {i : d → ℤ} (h : φ i < 0) : i ∈ lower φ := by
  simp only [lower,key,mem_ofPred_eq,Prod.Lex.toLex_lt_toLex,map_zero]
  exact Or.inl h

theorem zero_at_complete (a : ∀ i, φ i ≤ 0 → i ∈ A) : increment r φ A = 0 := by
  have e : lower φ ∩ A = lower φ :=
    inter_eq_left.mpr fun i h => a i (below h)
  simp [increment,e]

theorem zero_off (a : Ordered φ A) (n : ¬ Split φ A) : increment r φ A = 0 := by
  by_cases z : 0 ∈ A
  · apply zero_at_complete
    intro i hi
    rcases hi.eq_or_lt with e|l
    · exact of_not_not fun no => n ⟨i,e,fun w => no (w.mpr z)⟩
    · exact a i 0 (by simpa using l) z
  · simp [increment,z]

theorem active (v : ∀ i, 0 ≤ φ i → i ∈ A → i ∈ V)
    (vacant : r.γ (lower φ) = 0) :
    charge r φ A V V = increment r φ A := by
  have full : before φ A V V = lower φ ∩ A := by
    ext i
    change (i ∈ A ∧ (i ∉ V ∨ i ∈ V ∧ i ∈ lower φ)) ↔ i ∈ lower φ ∧ i ∈ A
    constructor
    · rintro ⟨inA,no|⟨_,low⟩⟩
      · exact ⟨strict (lt_of_not_ge fun le => no (v i le inA)),inA⟩
      · exact ⟨low,inA⟩
    · rintro ⟨l,a⟩
      exact ⟨a,or_iff_not_imp_left.mpr fun h => ⟨of_not_not h,l⟩⟩
  simp [charge,increment,full,vacant]

theorem compare (t : Typical φ A B V) (vacant : r.γ (lower φ) = 0) :
    charge r φ A V V - charge r φ B V V = increment r φ A := by
  rcases t.side with v|w
  · rw [active r (fun i g a => v i g (Or.inl a)) vacant,
      active r (fun i g b => v i g (Or.inr b)) vacant]
    have no : ¬ Split φ B := by
      rintro ⟨i,e,n⟩
      exact n (t.equal i 0 (by simpa using e))
    rw [zero_off r t.second no,sub_zero]
  · have same : before φ A V V = before φ B V V := by
      ext i
      simp only [before,mem_ofPred_eq]
      by_cases h : i ∈ V
      · by_cases l : i ∈ lower φ
        · obtain ⟨a,b⟩ := w i (below l)
          simp [a,b]
        · simp [h,l]
      · rw [t.same i h]
    obtain ⟨a,b⟩ := w 0 (map_zero φ).le
    rw [zero_at_complete r (fun i hi => (w i hi).1)]
    simp [charge,same,a,b]

theorem identity {X : Type*} (φ : X → Height d) (z : State X d)
    (t : Typical (φ z.1) (bits z.2.1) (bits z.2.2.1) (bits z.2.2.2))
    (vacant : ∀ ψ, r.γ (lower ψ) = 0) :
    value r φ z = increment r (φ z.1) (bits z.2.1) := by
  have e (P : Pattern d) : encode (bits P) = P := by ext i; simp [encode]
  have h := compare r t (vacant _)
  rw [← match_order,← match_order,e,e,e] at h
  exact h

#print axioms identity

end Lattice.RootIdentity
