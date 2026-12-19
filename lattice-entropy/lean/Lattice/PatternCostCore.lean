module

public import Lattice.Pattern

/-! Finite support and affine changes of integer level labels. -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace Lattice.Pattern

variable {G : Type*}

theorem row_support (q : Finset G → ℝ) (q0 : q ∅ = 0) (B : Finset G) (c : G → ℤ) :
    ∃ S : Finset ℤ, ∀ n ∉ S, row q B c n = 0 := by
  let C : ℤ := ∑ a ∈ B, |c a|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound (a : G) (ha : a ∈ B) : -C ≤ c a ∧ c a ≤ C :=
    abs_le.mp (Finset.single_le_sum (fun a _ => abs_nonneg (c a)) ha)
  refine ⟨Finset.Icc (-C) C,fun n hn => ?_⟩
  rw [Finset.mem_Icc] at hn
  by_cases h : n < -C
  · have e : B.filter (fun a => n < c a) = B :=
      Finset.filter_eq_self.mpr fun a ha => h.trans_le (hbound a ha).1
    have hn' : n < 0 := by omega
    simp [row,e,hn']
  · have hn' : C < n := by omega
    have e : B.filter (fun a => n < c a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun a ha => not_lt_of_ge ((hbound a ha).2.trans hn'.le)
    have hn0 : ¬n < 0 := by omega
    simp [row,e,hn0,q0]

theorem row_summable (q : Finset G → ℝ) (q0 : q ∅ = 0) (B : Finset G) (c : G → ℤ) :
    Summable (row q B c) := by
  obtain ⟨S,hS⟩ := row_support q q0 B c
  exact summable_of_ne_finset_zero hS

theorem cost_zero (q : Finset G → ℝ) (q0 : q ∅ = 0) (B : Finset G) :
    cost q B (fun _ => 0) = 0 := by
  have eq : row q B (fun _ => 0) = fun _ => 0 := by
    funext n
    by_cases h : n < 0 <;> simp [row,h,q0]
  rw [cost,eq,tsum_zero]

theorem indicator_sum (S : Finset ℤ) (x : ℝ) :
    HasSum (fun n : ℤ => if n ∈ S then x else 0) ((S.card:ℝ)*x) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
    (f := fun n : ℤ => if n ∈ S then x else 0)
    (s := S) (fun n hn => by simp [hn])
  simpa using h

def shiftStep (x : ℝ) (n i : ℤ) : ℝ := (if i+n<0 then x else 0) - if i<0 then x else 0

theorem shiftStep_sum (x : ℝ) (n : ℤ) : HasSum (shiftStep x n) (-(n:ℝ)*x) := by
  by_cases hn : 0 ≤ n
  · have eq : shiftStep x n = fun i => if i ∈ Finset.Ico (-n) 0 then -x else 0 := by
      funext i
      simp only [shiftStep,Finset.mem_Ico]
      split_ifs <;> first | omega | ring
    rw [eq]
    have h := indicator_sum (Finset.Ico (-n) 0) (-x)
    rw [Int.card_Ico,zero_sub,neg_neg] at h
    have hc : (n.toNat : ℝ) = (n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hc] at h
    simpa only [mul_neg,neg_mul] using h
  · have eq : shiftStep x n = fun i => if i ∈ Finset.Ico 0 (-n) then x else 0 := by
      funext i
      simp only [shiftStep,Finset.mem_Ico]
      split_ifs <;> first | omega | ring
    rw [eq]
    have h := indicator_sum (Finset.Ico 0 (-n)) x
    rw [Int.card_Ico,sub_zero] at h
    have hc : ((-n).toNat : ℝ) = ((-n:ℤ):ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -n by omega)
    rw [hc,Int.cast_neg] at h
    exact h

theorem row_shift (q : Finset G → ℝ) (B : Finset G) (c : G → ℤ) (n i : ℤ) :
    row q B (fun a => c a-n) i = row q B c (i+n)+shiftStep (q B) n i := by
  have ef : B.filter (fun a => i < c a-n) = B.filter (fun a => i+n < c a) := by
    exact Finset.filter_congr fun a _ => by omega
  unfold row shiftStep
  rw [ef]
  ring

theorem cost_shift (q : Finset G → ℝ) (q0 : q ∅ = 0) (B : Finset G)
    (c : G → ℤ) (n : ℤ) :
    cost q B (fun a => c a-n) = cost q B c-(n:ℝ)*q B := by
  have hs := (Equiv.addRight n).summable_iff.mpr (row_summable q q0 B c)
  have he := (Equiv.addRight n).tsum_eq (row q B c)
  change (∑' i : ℤ, row q B c (i+n)) = cost q B c at he
  have h := hs.hasSum.add (shiftStep_sum (q B) n)
  have h' := h.congr_fun fun i => row_shift q B c n i
  rw [show cost q B (fun a => c a-n) = _ from h'.tsum_eq]
  rw [show (∑' i : ℤ, (row q B c ∘ Equiv.addRight n) i) = cost q B c from he]
  ring

def doubleEquiv : ℤ × Fin 2 ≃ ℤ where
  toFun p := 2*p.1+(p.2.val:ℤ)
  invFun n := (n/2,⟨(n%2).toNat,by omega⟩)
  left_inv := by
    rintro ⟨n,i⟩
    have hi := i.isLt
    apply Prod.ext
    · dsimp
      omega
    · apply Fin.ext
      dsimp
      omega
  right_inv := by
    intro n
    dsimp
    have h := Int.ediv_mul_add_emod n 2
    omega

theorem row_double (q : Finset G → ℝ) (B : Finset G) (c : G → ℤ)
    (n : ℤ) (i : Fin 2) :
    row q B (fun a => 2*c a) (doubleEquiv (n,i)) = row q B c n := by
  have hi := i.isLt
  change row q B (fun a => 2*c a) (2*n+(i.val:ℤ)) = _
  have e : B.filter (fun a => 2*n+(i.val:ℤ) < 2*c a) = B.filter (fun a => n < c a) := by
    exact Finset.filter_congr fun a _ => by omega
  have hneg : (2*n+(i.val:ℤ) < 0) ↔ n < 0 := by omega
  simp only [row,e,hneg]

theorem cost_double (q : Finset G → ℝ) (q0 : q ∅ = 0) (B : Finset G) (c : G → ℤ) :
    cost q B (fun a => 2*c a) = 2*cost q B c := by
  let f := row q B (fun a => 2*c a)
  have hs := doubleEquiv.summable_iff.mpr (row_summable q q0 B (fun a => 2*c a))
  unfold cost
  rw [← doubleEquiv.tsum_eq f]
  change (∑' z : ℤ × Fin 2, (f ∘ doubleEquiv) z) = _
  rw [hs.tsum_prod]
  have h (n : ℤ) : (∑' i : Fin 2, (f ∘ doubleEquiv) (n,i)) = 2*row q B c n := by
    rw [tsum_fintype,Fin.sum_univ_two]
    simp only [Function.comp_apply,f,row_double]
    ring
  calc
    _ = ∑' n : ℤ, 2*row q B c n := tsum_congr h
    _ = _ := tsum_mul_left

#print axioms cost_shift
#print axioms cost_double
end Lattice.Pattern
