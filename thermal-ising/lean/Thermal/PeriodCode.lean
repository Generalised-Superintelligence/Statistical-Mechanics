module

public import Thermal.Patterns

/-!
# Counting configurations by errors in period prediction

Compare each spin with the spin one period to its west. The first
disagreement of two configurations with a fixed exterior gives different
error bits. Thus the code is bijective even in a disconnected volume.
Every error forces a failed window test if the window contains the two
sites of the comparison.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Cuts Thermal.Specification Thermal.SquareSignal
open Thermal.Periodic Thermal.Patterns

namespace Thermal.PeriodCode

def bits (n : ℕ) (A : Finset Plane) (q : State) (x : Config A) (i : A) :=
  decide (x i ≠ patch A q x (i.val - n • east))

def errors (A : Finset Plane) (z : Config A) := (univ.filter fun i => z i).card

variable {n : ℕ} {A S : Finset Plane} {q : State} {P : State → Prop}

theorem unique (p : 0 < n) (A : Finset Plane) (q : State) :
    Function.Injective (bits n A q) := by
  intro x y e
  by_contra h
  have a : (univ.filter fun i => x i ≠ y i).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,key⟩ := exists_min_image _ (fun i : A => i.val 0) a
  have ht := (mem_filter.mp hi).2
  have v : patch A q x (i.val - n • east) = patch A q y (i.val - n • east) := by
    unfold patch
    split
    · rename_i w
      by_contra d
      have u := key ⟨_,w⟩ (mem_filter.mpr ⟨mem_univ _,d⟩)
      change i.val 0 ≤ (i.val - n • east) 0 at u
      rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,show east 0 = 1 from rfl,mul_one] at u
      omega
    · rfl
  have b := congrFun e i
  simp only [bits,v] at b
  cases a₁ : x i <;> cases a₂ : y i <;>
    cases a₃ : patch A q y (i.val - n • east) <;> simp_all only [ne_eq,not_true_eq_false,
      Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,decide_true,decide_false]

theorem bijective (p : 0 < n) (A : Finset Plane) (q : State) :
    Function.Bijective (bits n A q) :=
  Finite.injective_iff_bijective.mp (unique p A q)

theorem detection (periodic : ∀ r, P r → Repeats n r)
    (z : (0 : Plane) ∈ S) (w : -(n • east) ∈ S)
    (A : Finset Plane) (q : State) (x : Config A) (i : A) (b : bits n A q x i) :
    i.val ∈ defects P S (patch A q x) := by
  intro r good
  by_contra! fit
  have f := fit 0 z
  have g := fit _ w
  rw [zero_add] at f
  rw [add_comm,← sub_eq_add_neg] at g
  have a := periodic r good (-(n • east)) east
  rw [neg_add_cancel] at a
  simp only [bits,decide_eq_true_eq] at b
  exact b ((show x i = patch A q x i.val by simp [patch]).trans
    (f.trans (a.trans g.symm)))

theorem count (periodic : ∀ r, P r → Repeats n r)
    (z : (0 : Plane) ∈ S) (w : -(n • east) ∈ S)
    (A : Finset Plane) (q : State) (x : Config A)
    (f : (defects P S (patch A q x)).Finite) :
    errors A (bits n A q x) ≤ (defects P S (patch A q x)).ncard := by
  let B := univ.filter fun i => bits n A q x i
  have sub : (Subtype.val '' (B : Set A)) ⊆ defects P S (patch A q x) := by
    rintro _ ⟨i,hi,rfl⟩
    exact detection periodic z w A q x i (mem_filter.mp hi).2
  have a := Set.ncard_le_ncard sub f
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset] at a

theorem factor (A : Finset Plane) (z : Config A) (c : ℝ) :
    Real.exp (c * errors A z) = ∏ i, if z i then Real.exp c else 1 := by
  rw [← prod_filter,prod_const,← Real.exp_nat_mul,mul_comm]
  rfl

theorem generating (p : 0 < n) (A : Finset Plane) (q : State) (c : ℝ) :
    (∑ x, Real.exp (c * errors A (bits n A q x))) = (1 + Real.exp c)^A.card := by
  rw [Function.Bijective.sum_comp (bijective p A q) (fun z => Real.exp (c * errors A z))]
  simp_rw [factor]
  rw [← Fintype.prod_sum (fun _ : A => fun b : Bool => if b then Real.exp c else 1)]
  simp [add_comm]

end Thermal.PeriodCode
