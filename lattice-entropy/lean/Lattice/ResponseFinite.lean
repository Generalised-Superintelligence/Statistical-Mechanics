module

public import Lattice.LayerResponse
public import Lattice.BlockSlopeUnion

/-!
# Finite matrix coordinates of the support-restricted operator inverse
-/

@[expose] public section
noncomputable section
open scoped lp ENNReal InnerProductSpace Classical
open ContinuousLinearMap InnerProductSpace
open Lattice.LayerFactor Lattice.LayerSchur Lattice.LayerResponse
namespace Lattice.ResponseFinite

variable {G : Type*}

abbrev P (S : Finset G) : Operator G := SiteMask.mask (S : Set G)

theorem entry_apply (A : Operator G) (i j : G) :
    entry A i j = A (point j) i := point_inner _ _

theorem restrict_sub (S : Finset G) (A B : Operator G) :
    restrict S (A-B) = restrict S A-restrict S B := by
  ext i j
  change entry (A-B) i.val j.val = entry A i.val j.val-entry B i.val j.val
  simp only [entry_apply,sub_apply,lp.coeFn_sub,Pi.sub_apply]

theorem restrict_add (S : Finset G) (A B : Operator G) :
    restrict S (A+B) = restrict S A+restrict S B := by
  ext i j
  change entry (A+B) i.val j.val = entry A i.val j.val+entry B i.val j.val
  simp only [entry_apply,add_apply,lp.coeFn_add,Pi.add_apply]

theorem restrict_smul (S : Finset G) (c : ℂ) (A : Operator G) :
    restrict S (c • A) = c • restrict S A := by
  ext i j
  change entry (c • A) i.val j.val = c • entry A i.val j.val
  simp only [entry_apply,smul_apply,lp.coeFn_smul,Pi.smul_apply]

theorem restrict_one [DecidableEq G] (S : Finset G) :
    restrict S (1 : Operator G) = 1 := by
  ext i j
  change entry (1 : Operator G) i.val j.val = (1:Matrix S S ℂ) i j
  rw [entry_apply]
  change point j.val i.val = (1:Matrix S S ℂ) i j
  rw [point_apply,Matrix.one_apply]
  by_cases h : i.val=j.val
  · rw [ite_eq_left h,ite_eq_left (Subtype.ext h)]
  rw [ite_eq_right h,ite_eq_right (fun e => h (congrArg Subtype.val e))]

theorem mask_product (S : Finset G) (A B : Operator G) (i j : G) :
    entry (A*P S*B) i j = ∑ k : S, entry A i k.val * entry B k.val j := by
  simp only [entry_apply,mul_apply_eq_comp,P]
  rw [SiteMask.mask_finset_sum]
  have e (k : G) (c : ℂ) : lp.single 2 k c = c • point k := by
    rw [point,← lp.single_smul,smul_eq_mul,mul_one]
  simp_rw [e,map_sum,map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem P_square (S : Finset G) : P S * P S = P S :=
  SiteMask.square _

theorem middle_left (S : Finset G) (A : Operator G) :
    P S * middle (P S) A = middle (P S) A := by
  unfold middle
  calc
    _ = (P S * P S)*Ring.inverse (diagonal (P S) A)*P S := by noncomm_ring
    _ = _ := by rw [P_square]

theorem middle_right (S : Finset G) (A : Operator G) :
    middle (P S) A * P S = middle (P S) A := by
  unfold middle
  calc
    _ = P S*Ring.inverse (diagonal (P S) A)*(P S*P S) := by noncomm_ring
    _ = _ := by rw [P_square]

private theorem diagonal_left (S : Finset G) (A : Operator G) :
    P S * diagonal (P S) A = P S*A*P S := by
  unfold diagonal
  rw [mul_add,mul_sub,mul_one,← mul_assoc (P S) (P S*A) (P S),
    ← mul_assoc (P S) (P S) A,P_square,sub_self,zero_add]

private theorem diagonal_right (S : Finset G) (A : Operator G) :
    diagonal (P S) A * P S = P S*A*P S := by
  unfold diagonal
  rw [add_mul,sub_mul,one_mul,mul_assoc (P S*A) (P S) (P S),P_square,sub_self,zero_add]

private theorem middle_solve (S : Finset G) (A : Operator G)
    (h : IsUnit (diagonal (P S) A)) :
    P S*A*middle (P S) A = P S := by
  let R := middle (P S) A
  have k : diagonal (P S) A * R = P S := by
    unfold R middle
    calc
      _ = (diagonal (P S) A * P S)*Ring.inverse (diagonal (P S) A)*P S := by noncomm_ring
      _ = (P S*diagonal (P S) A)*Ring.inverse (diagonal (P S) A)*P S := by
        rw [diagonal_right,diagonal_left]
      _ = _ := by
        rw [mul_assoc (P S),Ring.mul_inverse_cancel _ h,mul_one,P_square]
  have m : P S*R = R := middle_left S A
  have e : diagonal (P S) A * R = P S*A*R := by
    rw [diagonal,add_mul,sub_mul,one_mul,m,mul_assoc (P S*A),m,sub_self,zero_add]
  rw [← e,k]

/-- The restriction of the inverse on the eliminated sites is exactly
the inverse of the finite compressed matrix. -/
theorem restrict_middle [DecidableEq G] (S : Finset G) (A : Operator G)
    (h : IsUnit (diagonal (P S) A)) :
    restrict S (middle (P S) A) = (restrict S A)⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_right_inv
  ext i j
  change (∑ k : S, entry A i.val k.val * entry (middle (P S) A) k.val j.val) = (1:Matrix S S ℂ) i j
  rw [← mask_product S A (middle (P S) A),mul_assoc,middle_left]
  have z := congrArg (fun U : Operator G => entry U i.val j.val) (middle_solve S A h)
  change entry (P S*A*middle (P S) A) i.val j.val = entry (P S) i.val j.val at z
  rw [mul_assoc] at z
  simp only [entry_apply,mul_apply_eq_comp,P,SiteMask.mask_apply,Finset.mem_coe,
    ite_eq_left i.prop] at z
  have e := congrArg (fun M : Matrix S S ℂ => M i j) (restrict_one S)
  change entry (1 : Operator G) i.val j.val = (1:Matrix S S ℂ) i j at e
  rw [← e,entry_apply,entry_apply]
  change A (middle (P S) A (point j.val)) i.val = point j.val i.val
  exact z

end Lattice.ResponseFinite
