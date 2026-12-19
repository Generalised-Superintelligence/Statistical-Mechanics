module

public import Thermal.MatrixMass

/-!
# Resolving the two spatial inequalities

The first matrix transfers the cost of a fence to a covered site.
The second also charges for the response to a change of exterior
field. Truncate the intermediate sites and the number of steps
independently. The increasing limit dominates every finite sum in
both inequalities.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Thermal.MatrixMass

namespace Thermal.Feedback

variable {I : Type} [DecidableEq I]
variable {H M : I → I → ℝ} {a b : ℝ}

structure Small (H M : I → I → ℝ) (a b : ℝ) : Prop where
  site : Bound H a
  field : Bound M b
  first : 0 ≤ a
  second : 0 ≤ b
  room : (1 + 2*b)*(3*a) ≤ 2

abbrev State (I : Type) := (I → I → ℝ) × (I → I → ℝ)

def step (H M : I → I → ℝ) (S : Finset I) (x : State I) : State I :=
  (product S H x.2,fun i j => dirac i j + x.1 i j + 2 * product S M x.1 i j)

def good (a : ℝ) (x : State I) := Bound x.1 (3*a) ∧ Bound x.2 3

def iter (H M : I → I → ℝ) (S : Finset I) : ℕ → State I
  | 0 => (fun _ _ => 0,fun _ _ => 0)
  | n+1 => step H M S (iter H M S n)

variable (p : Small H M a b) {x y : State I} {S T : Finset I}

include p in
theorem preserve (q : good a x) : good a (step H M S x) := by
  have ha := p.first
  have hb := p.second
  exact ⟨enlarge (multiply p.site q.2 ha (by norm_num) S) (le_of_eq (mul_comm _ _)),
    enlarge (MatrixMass.add (MatrixMass.add MatrixMass.identity q.1)
      (MatrixMass.scale (multiply p.field q.1 hb (by positivity) S) (by norm_num : (0:ℝ) ≤ 2)))
        (by linarith only [p.room])⟩

include p in
theorem grows (r : S ⊆ T) (q : good a y) (l : x ≤ y) : step H M S x ≤ step H M T y := by
  refine ⟨grow r p.site q.2 l.2,fun i j => ?_⟩
  exact add_le_add (add_le_add le_rfl (l.1 i j))
    (mul_le_mul_of_nonneg_left (grow r p.field q.1 l.1 i j) (by norm_num))

include p in
theorem okay (S : Finset I) (n : ℕ) : good a (iter H M S n) := by
  induction n with
  | zero => exact ⟨MatrixMass.empty (mul_nonneg (by norm_num) p.first),MatrixMass.empty (by norm_num)⟩
  | succ n ih => exact preserve p ih

include p in
theorem more (n : ℕ) (r : S ⊆ T) : iter H M S n ≤ iter H M T n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact grows p r (okay p T n) ih

include p in
theorem longer (S : Finset I) : Monotone (iter H M S) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    have e := okay p S 1
    exact ⟨e.1.nn,e.2.nn⟩
  | succ n ih => exact grows p (Subset.refl S) (okay p S (n+1)) ih

abbrev Index (I : Type) := Finset I × ℕ

def stage (H M : I → I → ℝ) (t : Index I) := iter H M t.1 t.2

include p in
theorem increasing : Monotone (stage H M) :=
  fun s t r => (more p s.2 r.1).trans (longer p t.1 r.2)

def solution (H M : I → I → ℝ) : State I :=
  (fun i j => ⨆ t, (stage H M t).1 i j,fun i j => ⨆ t, (stage H M t).2 i j)

include p in
theorem above (t : Index I) : stage H M t ≤ solution H M := by
  refine ⟨fun i j => le_ciSup (f := fun s => (stage H M s).1 i j) ?_ t,
    fun i j => le_ciSup (f := fun s => (stage H M s).2 i j) ?_ t⟩
  · exact ⟨3*a,by rintro _ ⟨v,rfl⟩; exact entry (okay p v.1 v.2).1 i j⟩
  · exact ⟨3,by rintro _ ⟨v,rfl⟩; exact entry (okay p v.1 v.2).2 i j⟩

include p in
theorem converge (i j : I) :
    Tendsto (fun t => (stage H M t).1 i j) atTop (𝓝 ((solution H M).1 i j)) ∧
    Tendsto (fun t => (stage H M t).2 i j) atTop (𝓝 ((solution H M).2 i j)) := by
  refine ⟨tendsto_atTop_ciSup (fun _ _ r => (increasing p r).1 i j) ?_,
    tendsto_atTop_ciSup (fun _ _ r => (increasing p r).2 i j) ?_⟩
  · exact ⟨3*a,by rintro _ ⟨v,rfl⟩; exact entry (okay p v.1 v.2).1 i j⟩
  · exact ⟨3,by rintro _ ⟨v,rfl⟩; exact entry (okay p v.1 v.2).2 i j⟩

include p in
theorem finite : good a (solution H M) :=
  ⟨MatrixMass.limit (fun t : Index I => (okay p t.1 t.2).1) (fun i j => (converge p i j).1),
   MatrixMass.limit (fun t : Index I => (okay p t.1 t.2).2) (fun i j => (converge p i j).2)⟩

include p in
theorem approximate (S : Finset I) (t : Index I) :
    step H M S (stage H M t) ≤ solution H M := by
  have r := grows p (subset_union_left (s₁ := S) (s₂ := t.1)) (okay p (S ∪ t.1) t.2)
    (more p t.2 (subset_union_right (s₁ := S) (s₂ := t.1)))
  exact r.trans (above p (S ∪ t.1,t.2+1))

include p in
theorem dominates (S : Finset I) : step H M S (solution H M) ≤ solution H M := by
  constructor
  · intro i j
    exact le_of_tendsto (tendsto_finsetSum S fun k _ => ((converge p k j).2.const_mul (H i k)))
      (Eventually.of_forall fun t => (approximate p S t).1 i j)
  · intro i j
    have q := tendsto_finsetSum S fun k _ => ((converge p k j).1.const_mul (M i k))
    have r := ((converge p i j).1.const_add (dirac i j)).add (q.const_mul 2)
    exact le_of_tendsto r (Eventually.of_forall fun t => (approximate p S t).2 i j)

end Thermal.Feedback
