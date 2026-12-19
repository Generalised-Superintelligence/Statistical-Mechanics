module

public import Continuum.PatchGrid
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fintype.Pi

/-!
# Unit-scale covering number of a dilated Lipschitz image
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical NNReal Pointwise
namespace Continuum.PatchCover

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S P : Set E} {A B : ℝ}

def Chart (m : ℕ) (S : Set E) : Prop :=
  ∃ (X : Set (Fin m → ℝ)) (φ : (Fin m → ℝ) → E) (L : ℝ≥0),
    Bornology.IsBounded X ∧ LipschitzOnWith L φ X ∧ S ⊆ φ '' X

def Bound (m : ℕ) (S : Set E) (A : ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ v : Finset E, (v.card:ℝ) ≤ A*r^m ∧
    ∀ x ∈ S, ∃ y ∈ v, dist (r • x) y ≤ 1

theorem size {r R L : ℝ} (h : 1 ≤ r) (p : 0 ≤ R) (l : 0 ≤ L) (m : ℕ) :
    (Fintype.card (Fin m → Fin (⌊2*R*(r*(L+1))⌋₊+1)):ℝ) ≤ (2*R*(L+1)+1)^m*r^m := by
  have z : 0 < r := by linarith
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,← mul_pow,
    Nat.cast_add,Nat.cast_one]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  linarith [Nat.floor_le (show 0 ≤ 2*R*(r*(L+1)) by positivity)]

theorem chart (h : Chart m S) : ∃ A : ℝ, 0 ≤ A ∧ Bound m S A := by
  obtain ⟨X,φ,L,b,d,u⟩ := h
  obtain ⟨C,w⟩ := b.exists_norm_le
  let R := |C|
  have p : 0 ≤ R := abs_nonneg _
  refine ⟨(2*R*(L+1:ℝ)+1)^m,by positivity,?_⟩
  intro r t
  have j : 0 < r := by linarith
  let s := r*((L:ℝ)+1)
  have g : 0 < s := by unfold s; positivity
  obtain ⟨f,k⟩ := PatchGrid.encode g (fun x h => (w x h).trans (le_abs_self C))
  have e (x y : X) (v : f x = f y) : dist (r • φ x.val) (r • φ y.val) ≤ 1 := by
    rw [dist_smul₀,Real.norm_of_nonneg j.le]
    calc
      _ ≤ r * (L * dist x.val y.val) := mul_le_mul_of_nonneg_left
        (d.dist_le_mul _ x.2 _ y.2) j.le
      _ ≤ r * (((L:ℝ)+1)*(1/s)) := by
        gcongr
        · exact le_add_of_nonneg_right zero_le_one
        exact k x y v
      _ = 1 := by rw [← mul_assoc,← show s = r*((L:ℝ)+1) from rfl,mul_one_div,div_self g.ne']
  let _ : Inhabited E := ⟨0⟩
  obtain ⟨v,a,b⟩ := PatchGrid.net f (fun x : X => r • φ x.val) e
  refine ⟨v,le_trans (Nat.cast_le.mpr a) (size t p L.coe_nonneg m),?_⟩
  intro x y
  obtain ⟨z,c,rfl⟩ := u y
  exact b ⟨z,c⟩

theorem empty (m : ℕ) : Bound m (∅ : Set E) 0 :=
  fun r _ => ⟨∅,by simp,by simp⟩

theorem mono (h : Bound m S A) (t : P ⊆ S) : Bound m P A := by
  intro r p
  obtain ⟨v,l,o⟩ := h r p
  exact ⟨v,l,fun x i => o x (t i)⟩

theorem union (h : Bound m S A) (t : Bound m P B) : Bound m (S ∪ P) (A+B) := by
  intro r p
  obtain ⟨v,l,o⟩ := h r p
  obtain ⟨u,k,j⟩ := t r p
  refine ⟨v ∪ u,?_,?_⟩
  · rw [add_mul]
    refine le_trans ?_ (add_le_add l k)
    exact_mod_cast Finset.card_union_le v u
  intro x h
  rcases h with h|h
  · obtain ⟨y,a,b⟩ := o x h
    exact ⟨y,Finset.mem_union_left _ a,b⟩
  obtain ⟨y,a,b⟩ := j x h
  exact ⟨y,Finset.mem_union_right _ a,b⟩

/-- Every point has a neighborhood covered by the image of a bounded
subset of a parameter cube under a Lipschitz map. -/
def Local (m : ℕ) (S : Set E) : Prop :=
  ∀ x ∈ S, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ Chart m (S ∩ U)

theorem glue {I : Type*} {f : I → Set E} (s : Finset I) (h : ∀ i ∈ s, Chart m (f i)) :
    ∃ A : ℝ, 0 ≤ A ∧ Bound m (⋃ i ∈ s, f i) A := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
             exact ⟨0,le_rfl,empty m⟩
  | insert a s h₀ ih =>
    obtain ⟨A,p,g⟩ := chart (h _ (Finset.mem_insert_self ..))
    obtain ⟨B,q,w⟩ := ih (fun i j => h i (Finset.mem_insert_of_mem j))
    rw [Finset.set_biUnion_insert]
    exact ⟨A+B,add_nonneg p q,union g w⟩

theorem compact (k : IsCompact S) (h : Local m S) :
    ∃ A : ℝ, 0 ≤ A ∧ Bound m S A := by
  let V := {U : Set E | IsOpen U ∧ Chart m (S ∩ U)}
  have e : S ⊆ ⋃ U ∈ V, id U := by
    intro x d
    obtain ⟨U,v,l,a⟩ := h x d
    exact mem_iUnion₂.mpr ⟨U,⟨v,a⟩,l⟩
  obtain ⟨s,u,b,o⟩ := k.elim_finite_subcover_image (b := V) (c := id) (fun _ i => i.1) e
  obtain ⟨A,p,a⟩ := glue (m := m) (f := fun U => S ∩ U) b.toFinset
    (fun _ i => (u (b.mem_toFinset.mp i)).2)
  refine ⟨A,p,mono a ?_⟩
  intro x l
  obtain ⟨U,v,d⟩ := mem_iUnion₂.mp (o l)
  exact mem_iUnion₂.mpr ⟨U,b.mem_toFinset.mpr v,l,d⟩

end Continuum.PatchCover
