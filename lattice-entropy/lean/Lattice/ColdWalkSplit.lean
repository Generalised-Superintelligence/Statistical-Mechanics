module

public import Lattice.ColdWalkKernel

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace Lattice.ColdWalk

variable {ι G : Type*}

/-- Identify assignments on two disjoint blocks with assignments on their union. -/
def join (b t : Finset ι) (p : (b → G) × (t → G)) (i : ↥(b ∪ t)) : G :=
  if h : i.1 ∈ b then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩

def splitEquiv (b t : Finset ι) (disj : Disjoint b t) :
    ((b → G) × (t → G)) ≃ (↥(b ∪ t) → G) where
  toFun := join b t
  invFun z := (fun i ↦ z ⟨i.1, Finset.mem_union_left _ i.2⟩,
               fun i ↦ z ⟨i.1, Finset.mem_union_right _ i.2⟩)
  left_inv p := by
    apply Prod.ext
    · funext i
      simp [join, i.2]
    · funext i
      have hn : i.1 ∉ b := fun h ↦ Finset.disjoint_left.mp disj h i.2
      simp [join, hn]
  right_inv z := by
    funext i
    unfold join
    split <;> rfl

variable [AddCommGroup G]

def extend (s : Finset ι) (z : s → G) (i : ι) : G := if h : i ∈ s then z ⟨i, h⟩ else 0

@[simp] theorem extend_mem (s : Finset ι) (z : s → G) (i : ι) (h : i ∈ s) :
    extend s z i = z ⟨i, h⟩ := by simp [extend, h]

theorem extend_join_left (b t : Finset ι) (p : (b → G) × (t → G)) (i : ι) (hi : i ∈ b) :
    extend (b ∪ t) (join b t p) i = extend b p.1 i := by
  simp [extend, join, hi, Finset.mem_union_left t hi]

theorem extend_join_right (b t : Finset ι) (disj : Disjoint b t)
    (p : (b → G) × (t → G)) (i : ι) (hi : i ∈ t) :
    extend (b ∪ t) (join b t p) i = extend t p.2 i := by
  have hn : i ∉ b := fun h ↦ Finset.disjoint_left.mp disj h hi
  simp [extend, join, hn, hi, Finset.mem_union_right b hi]

theorem mass_eq_prod_extend (s : Finset ι) (c : G → ℂ) (z : s → G) :
    mass c z = ∏ i ∈ s, c (extend s z i) := by
  unfold mass
  rw [← Finset.prod_coe_sort s (fun i ↦ c (extend s z i))]
  apply Finset.prod_congr rfl
  intro i _
  simp [i.2]

theorem mass_join (b t : Finset ι) (disj : Disjoint b t) (c : G → ℂ) (p : (b → G) × (t → G)) :
    mass c (join b t p) = mass c p.1 * mass c p.2 := by
  rw [mass_eq_prod_extend (b ∪ t), Finset.prod_union disj,
    mass_eq_prod_extend b, mass_eq_prod_extend t]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [extend_join_left _ _ _ _ hi]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [extend_join_right _ _ disj _ _ hi]

/-- Forward displacement of a labelled block. This matches the convention
`Crystal.compression c A i j = c (j - i)`. -/
def step (z : ι → G) (b : Finset ι) : G := ∑ i ∈ b, z i

theorem step_extend (b : Finset ι) (z : b → G) : step (extend b z) b = ∑ i, z i := by
  rw [step, ← Finset.sum_coe_sort b (extend b z)]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.2]

theorem step_join_head (b t : Finset ι) (p : (b → G) × (t → G)) :
    step (extend (b ∪ t) (join b t p)) b = ∑ i, p.1 i := by
  rw [← step_extend b p.1]
  apply Finset.sum_congr rfl
  intro i hi
  exact extend_join_left b t p i hi

theorem step_join_tail (b t f : Finset ι) (disj : Disjoint b t) (hf : f ⊆ t)
    (p : (b → G) × (t → G)) : step (extend (b ∪ t) (join b t p)) f = step (extend t p.2) f := by
  apply Finset.sum_congr rfl
  intro i hi
  exact extend_join_right b t disj p i (hf hi)

/-- A walk from x to y along the given ordered blocks, staying in A
after every block jump. The initial point is supplied separately. -/
def path (A : Finset G) (z : ι → G) : List (Finset ι) → G → G → Prop
  | [], x, y => x = y
  | b :: l, x, y => x + step z b ∈ A ∧ path A z l (x + step z b) y

theorem path_congr (A : Finset G) (z v : ι → G) (l : List (Finset ι))
    (h : ∀ b ∈ l, step z b = step v b) (x y : G) : path A z l x y ↔ path A v l x y := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    rw [path, path, h b (List.mem_cons_self)]
    rw [ih (fun f hf ↦ h f (List.mem_cons_of_mem _ hf))]

theorem used_cons (b : Finset ι) (l : List (Finset ι)) :
    Continuum.BlockRotation.used (b :: l) = b ∪ Continuum.BlockRotation.used l := by
  ext i
  rw [Finset.mem_union, Continuum.BlockRotation.used_iff, Continuum.BlockRotation.used_iff]
  constructor
  · rintro ⟨f, hf, hi⟩
    rcases List.mem_cons.mp hf with h | h
    · exact Or.inl (h ▸ hi)
    · exact Or.inr ⟨f, h, hi⟩
  · rintro (hi | ⟨f, hf, hi⟩)
    · exact ⟨b, List.mem_cons_self, hi⟩
    · exact ⟨f, List.mem_cons_of_mem _ hf, hi⟩

theorem block_subset_used (l : List (Finset ι)) (b : Finset ι) (hb : b ∈ l) :
    b ⊆ Continuum.BlockRotation.used l := by
  intro i hi
  exact Continuum.BlockRotation.used_iff.mpr ⟨b, hb, hi⟩

theorem disjoint_used (b : Finset ι) (l : List (Finset ι)) (h : ∀ f ∈ l, Disjoint b f) :
    Disjoint b (Continuum.BlockRotation.used l) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨f, hf, hjf⟩ := Continuum.BlockRotation.used_iff.mp hj
  exact Finset.disjoint_left.mp (h f hf) hi hjf

end Lattice.ColdWalk
