module

public import Continuum.BoxEstimator

/-!
# Three parallel slabs and their unions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace Metric
open scoped Classical Pointwise ENNReal NNReal
open Continuum.Band (Window move)
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin tube)
open Continuum.WindowVariation (Variation)
open Continuum.MixedWindow (Cuts mixed combined)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Rectangles (cell box)
open Continuum.WindowSlice (slice crop cut)
open Continuum.BoxAverage (sample reduced localTerm)
open Continuum.WidthOperator (Valid applyAll)
open Continuum.WidthChange (second Curvature)
open Function (update)
namespace Continuum.AxisSlab

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w v : ι → ℝ}

variable (w : ι → ℝ) (i : ι) (a : ℝ)

def slab (l u : ℝ) := move (box b (update w i (u-l))) (l • b i)

def outer := box b (fun _ => 4)

omit [FiniteDimensional ℝ E] in
theorem origin (u : ℝ) : slab b w i 0 u = box b (update w i u) := by
  apply Rectangles.ext
  intro x
  change x-(0:ℝ) • b i ∈ (box b (update w i (u-0))).region ↔ _
  simp

theorem thin (l u R : ℝ) :
    Thin (slab b w i l u).region R (BoxTube.cost E ι R) :=
  BoxTube.shifted b _ _ _

omit [FiniteDimensional ℝ E] in
theorem member (l u : ℝ) (x : E) :
    x ∈ (slab b w i l u).region ↔ ⟪b i,x⟫_ℝ ∈ Ico l u ∧
      ∀ j, j ≠ i → ⟪b j,x⟫_ℝ ∈ Ico 0 (w j) := by
  change (∀ j, ⟪b j,x-l • b i⟫_ℝ ∈ Ico 0 (update w i (u-l) j)) ↔ _
  have h : ⟪b i,x-l • b i⟫_ℝ ∈ Ico 0 (update w i (u-l) i) ↔
      ⟪b i,x⟫_ℝ ∈ Ico l u := by
    rw [Function.update_self,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one,mem_Ico,mem_Ico]
    exact ⟨fun g => ⟨by linarith [g.1],by linarith [g.2]⟩,
      fun g => ⟨by linarith [g.1],by linarith [g.2]⟩⟩
  have k (j) (p : j ≠ i) : ⟪b j,x-l • b i⟫_ℝ ∈ Ico 0 (update w i (u-l) j) ↔
      ⟪b j,x⟫_ℝ ∈ Ico 0 (w j) := by
    rw [Function.update_of_ne p,inner_sub_right,real_inner_smul_right,
      b.orthonormal.2 p,mul_zero,sub_zero]
  constructor
  · exact fun g => ⟨h.mp (g i),fun j p => (k j p).mp (g j)⟩
  rintro ⟨y,z⟩ j
  by_cases p : j = i
  · subst j
    exact h.mpr y
  exact (k j p).mpr (z j p)

omit [FiniteDimensional ℝ E] in
theorem join {l m u : ℝ} (p : l ≤ m) (q : m ≤ u) :
    Band.union (slab b w i l m) (slab b w i m u) = slab b w i l u := by
  apply Rectangles.ext
  intro x
  change x ∈ (slab b w i l m).region ∪ (slab b w i m u).region ↔ _
  rw [mem_union,member,member,member,← or_and_right,← mem_union,Ico_union_Ico_eq_Ico p q]

omit [FiniteDimensional ℝ E] in
theorem separate {l m n u : ℝ} (p : m ≤ n) :
    Disjoint (slab b w i l m).region (slab b w i n u).region := by
  refine disjoint_left.mpr ?_
  intro x h k
  exact (not_lt_of_ge (p.trans ((member b w i n u x).mp k).1.1))
    ((member b w i l m x).mp h).1.2

omit [FiniteDimensional ℝ E] in
theorem cover {l u : ℝ} (p : 0 ≤ l) (q : u ≤ 4) (v : Valid w) :
    (slab b w i l u).region ⊆ (outer b).region := by
  intro x h j
  obtain ⟨g,k⟩ := (member b w i l u x).mp h
  by_cases e : j = i
  · subst j
    exact ⟨p.trans g.1,g.2.trans_le q⟩
  exact ⟨(k j e).1,(k j e).2.trans_le (v j).2⟩

def first := slab b w i 0 1
def last := slab b w i (a+1) (a+2)
def middle := slab b w i 1 (a+1)

omit [FiniteDimensional ℝ E] in
theorem cuts (p : 1 ≤ a) (q : a ≤ 2) (v : Valid w) :
    Cuts (outer b) (first b w i) (last b w i a) (middle b w i a) := by
  refine ⟨?_,separate b w i (by linarith),separate b w i le_rfl,
    (separate b w i le_rfl).symm⟩
  exact union_subset (union_subset (cover b w i le_rfl (by norm_num) v)
    (cover b w i (by linarith) (by linarith) v)) (cover b w i zero_le_one (by linarith) v)

omit [FiniteDimensional ℝ E] in
theorem gap (p : 1 ≤ a) : Gap (first b w i) (last b w i a) 1 := by
  intro x h y k
  have j := ((member b w i 0 1 x).mp h).1.2
  have l := ((member b w i (a+1) (a+2) y).mp k).1.1
  have u := abs_real_inner_le_norm (b i) (y-x)
  rw [inner_sub_right,b.norm_eq_one,one_mul,← dist_eq_norm,dist_comm] at u
  linarith [le_abs_self (⟪b i,y⟫_ℝ-⟪b i,x⟫_ℝ)]

omit [FiniteDimensional ℝ E] in
theorem joins (p : 1 ≤ a) :
    Band.union (first b w i) (middle b w i a) = box b (update w i (a+1)) ∧
    Band.union (last b w i a) (middle b w i a) = slab b w i 1 (a+2) ∧
    combined (first b w i) (last b w i a) (middle b w i a) = box b (update w i (a+2)) := by
  have k : Band.union (last b w i a) (middle b w i a) = slab b w i 1 (a+2) := by
    rw [show Band.union (last b w i a) (middle b w i a) =
      Band.union (middle b w i a) (last b w i a) from Rectangles.ext (fun _ => or_comm)]
    exact join b w i (by linarith) (by linarith)
  have j : combined (first b w i) (last b w i a) (middle b w i a) =
      Band.union (first b w i) (Band.union (last b w i a) (middle b w i a)) :=
    Rectangles.ext (fun _ => or_assoc)
  refine ⟨?_,k,?_⟩
  · rw [first,middle,join b w i zero_le_one (by linarith),origin]
  rw [j,k,first,join b w i zero_le_one (by linarith),origin]

end Continuum.AxisSlab
