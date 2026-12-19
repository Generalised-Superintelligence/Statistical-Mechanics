module

public import Lattice.CropBox

/-! Three disjoint slabs realizing an integer-box second width difference. -/

@[expose] public section
noncomputable section
open Set Function
open scoped Classical BigOperators Pointwise
open Lattice.CropBox
namespace Lattice.CropSecond

variable {d : Type*} [Fintype d]

def middleWidth (r : ℕ) (a : ℝ) : ℤ := ⌊(r:ℝ)*a⌋
def step (r : ℕ) (i : d) : Grid d := update 0 i (r:ℤ)

def low (w : d → ℝ) (i : d) (a : ℝ) (r : ℕ) :=
  (rect r (update w i (a+2))).filter fun x => x i < (r:ℤ)

def middle (w : d → ℝ) (i : d) (a : ℝ) (r : ℕ) :=
  (rect r (update w i (a+2))).filter fun x =>
    (r:ℤ) ≤ x i ∧ x i < (r:ℤ)+middleWidth r a

def high (w : d → ℝ) (i : d) (a : ℝ) (r : ℕ) :=
  (rect r (update w i (a+2))).filter fun x => (r:ℤ)+middleWidth r a ≤ x i

def others (w : d → ℝ) (i : d) (r : ℕ) (x : Grid d) : Prop :=
  ∀ j, j ≠ i → 0 ≤ x j ∧ x j < ⌊(r:ℝ)*w j⌋

theorem mem_rect (r : ℕ) (w : d → ℝ) (x : Grid d) :
    x ∈ rect r w ↔ ∀ j, 0 ≤ x j ∧ x j < ⌊(r:ℝ)*w j⌋ := by
  simp only [rect,box,Fintype.mem_piFinset,Finset.mem_Ico,Pi.smul_apply,smul_eq_mul]

theorem mem_updated_rect (w : d → ℝ) (i : d) (a : ℝ) (r : ℕ) (x : Grid d) :
    x ∈ rect r (update w i a) ↔ others w i r x ∧
      0 ≤ x i ∧ x i < middleWidth r a := by
  rw [mem_rect]
  constructor
  · intro h
    refine ⟨fun j hj => ?_,?_⟩
    · simpa only [update_of_ne hj] using h j
    · simpa only [middleWidth,update_self] using h i
  · rintro ⟨h,h'⟩ j
    by_cases e : j=i
    · subst j
      simpa only [middleWidth,update_self] using h'
    · simpa only [update_of_ne e] using h j e

theorem width_add_one (r : ℕ) (a : ℝ) :
    middleWidth r (a+1) = middleWidth r a + (r:ℤ) := by
  unfold middleWidth
  rw [mul_add,mul_one,Int.floor_add_natCast]

theorem width_add_two (r : ℕ) (a : ℝ) :
    middleWidth r (a+2) = middleWidth r a + 2*(r:ℤ) := by
  rw [show a+2=a+1+1 by ring,width_add_one,width_add_one]
  ring

theorem width_ge_r (r : ℕ) {a : ℝ} (ha : 1≤a) :
    (r:ℤ) ≤ middleWidth r a := by
  unfold middleWidth
  exact Int.le_floor.mpr (by rw [Int.cast_natCast]; nlinarith [Nat.cast_nonneg (α:=ℝ) r])

omit [Fintype d] in
theorem step_self (r : ℕ) (i : d) : step r i i = (r:ℤ) := update_self ..

omit [Fintype d] in
theorem step_other (r : ℕ) {i j : d} (h : j≠i) : step r i j = 0 := by
  simp [step,update_of_ne h]

theorem mem_shifted_rect (w : d → ℝ) (i : d) (a : ℝ) (r : ℕ) (x : Grid d) :
    x ∈ (rect r (update w i a)).image (fun y => y+step r i) ↔
      others w i r x ∧ (r:ℤ) ≤ x i ∧ x i < middleWidth r a+(r:ℤ) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨ho,lo,hi⟩ := (mem_updated_rect w i a r y).mp hy
    refine ⟨fun j hj => ?_,?_⟩
    · simpa only [Pi.add_apply,step_other r hj,add_zero] using ho j hj
    · rw [Pi.add_apply,step_self]
      omega
  · rintro ⟨ho,lo,hi⟩
    refine ⟨x-step r i,(mem_updated_rect w i a r _).mpr ⟨fun j hj => ?_,?_⟩,sub_add_cancel _ _⟩
    · simpa only [Pi.sub_apply,step_other r hj,sub_zero] using ho j hj
    · rw [Pi.sub_apply,step_self]
      omega

theorem low_subset (w : d→ℝ) (i : d) (a : ℝ) (r : ℕ) :
    low w i a r ⊆ rect r (update w i (a+2)) := Finset.filter_subset _ _
theorem middle_subset (w : d→ℝ) (i : d) (a : ℝ) (r : ℕ) :
    middle w i a r ⊆ rect r (update w i (a+2)) := Finset.filter_subset _ _
theorem high_subset (w : d→ℝ) (i : d) (a : ℝ) (r : ℕ) :
    high w i a r ⊆ rect r (update w i (a+2)) := Finset.filter_subset _ _

theorem low_high_separation (w : d→ℝ) (i : d) {a : ℝ} (ha : 1≤a) (r : ℕ)
    {x y : Grid d} (hx : x ∈ low w i a r) (hy : y ∈ high w i a r) :
    (r:ℤ) ≤ y i-x i := by
  have h₁ := (Finset.mem_filter.mp hx).2
  have h₂ := (Finset.mem_filter.mp hy).2
  have h₃ := width_ge_r r ha
  omega

theorem disjoint_low_middle (w : d→ℝ) (i : d) (a : ℝ) (r : ℕ) :
    Disjoint (low w i a r) (middle w i a r) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h₁ := (Finset.mem_filter.mp hx).2
  have h₂ := (Finset.mem_filter.mp hy).2.1
  omega

theorem disjoint_middle_high (w : d→ℝ) (i : d) (a : ℝ) (r : ℕ) :
    Disjoint (middle w i a r) (high w i a r) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h₁ := (Finset.mem_filter.mp hx).2.2
  have h₂ := (Finset.mem_filter.mp hy).2
  omega

theorem disjoint_low_high (w : d→ℝ) (i : d) {a : ℝ} (ha : 1≤a) (r : ℕ) :
    Disjoint (low w i a r) (high w i a r) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have h₁ := (Finset.mem_filter.mp hx).2
  have h₂ := (Finset.mem_filter.mp hy).2
  have h₃ := width_ge_r r ha
  omega

theorem partition (w : d→ℝ) (i : d) (a : ℝ) (r : ℕ) :
    low w i a r ∪ high w i a r ∪ middle w i a r = rect r (update w i (a+2)) := by
  ext x
  simp only [low,high,middle,Finset.mem_union,Finset.mem_filter]
  by_cases hx : x∈rect r (update w i (a+2))
  · simp only [hx,true_and,iff_true]
    omega
  · simp [hx]

theorem middle_eq (w : d→ℝ) (i : d) {a : ℝ} (ha : 1≤a) (r : ℕ) :
    middle w i a r = (rect r (update w i a)).image (fun x => x+step r i) := by
  ext x
  rw [middle,Finset.mem_filter,mem_updated_rect,width_add_two,mem_shifted_rect]
  have hr : 0≤(r:ℤ) := Int.natCast_nonneg _
  have hb := width_ge_r r ha
  constructor
  · rintro ⟨⟨ho,lo,hi⟩,l,u⟩
    exact ⟨ho,l,by omega⟩
  · rintro ⟨ho,l,u⟩
    exact ⟨⟨ho,by omega,by omega⟩,l,by omega⟩

theorem low_middle_eq (w : d→ℝ) (i : d) {a : ℝ} (ha : 1≤a) (r : ℕ) :
    low w i a r ∪ middle w i a r = rect r (update w i (a+1)) := by
  ext x
  simp only [low,middle,Finset.mem_union,Finset.mem_filter,mem_updated_rect,
    width_add_one,width_add_two]
  have hr : 0≤(r:ℤ) := Int.natCast_nonneg _
  have hb := width_ge_r r ha
  constructor
  · rintro (⟨⟨ho,l,u⟩,v⟩|⟨⟨ho,l,u⟩,v,z⟩) <;> exact ⟨ho,l,by omega⟩
  · rintro ⟨ho,l,u⟩
    by_cases k : x i < (r:ℤ)
    · exact Or.inl ⟨⟨ho,l,by omega⟩,k⟩
    · exact Or.inr ⟨⟨ho,l,by omega⟩,by omega,by omega⟩

theorem high_middle_eq (w : d→ℝ) (i : d) {a : ℝ} (ha : 1≤a) (r : ℕ) :
    high w i a r ∪ middle w i a r =
      (rect r (update w i (a+1))).image (fun x => x+step r i) := by
  ext x
  simp only [high,middle,Finset.mem_union,Finset.mem_filter,mem_updated_rect,
    mem_shifted_rect,width_add_one,width_add_two]
  have hr : 0≤(r:ℤ) := Int.natCast_nonneg _
  have hb := width_ge_r r ha
  constructor
  · rintro (⟨⟨ho,l,u⟩,v⟩|⟨⟨ho,l,u⟩,v,z⟩) <;> exact ⟨ho,by omega,by omega⟩
  · rintro ⟨ho,l,u⟩
    by_cases k : (r:ℤ)+middleWidth r a ≤ x i
    · exact Or.inl ⟨⟨ho,by omega,by omega⟩,k⟩
    · exact Or.inr ⟨⟨ho,by omega,by omega⟩,l,by omega⟩

#print axioms partition
#print axioms middle_eq
#print axioms high_middle_eq
#print axioms low_high_separation

end Lattice.CropSecond
