module

public import Lattice.BlockSlope
public import Mathlib.Data.Finset.Basic

/-!
# Reindexing the Schur trace identity on a disjoint union of sites
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Classical Matrix
namespace Lattice.BlockSlope

variable {G : Type*} [DecidableEq G]

def block (m : G → G → ℂ) (S T : Finset G) : Matrix S T ℂ :=
  fun i j => m i.val j.val

def unionEquiv (S T : Finset G) (h : Disjoint S T) : (S⊕T) ≃ ↥(S∪T) where
  toFun := Sum.elim
    (fun i => ⟨i.val,Finset.mem_union_left T i.prop⟩)
    (fun j => ⟨j.val,Finset.mem_union_right S j.prop⟩)
  invFun := fun i =>
    if H : i.val ∈ S then Sum.inl ⟨i.val,H⟩
    else Sum.inr ⟨i.val,(Finset.mem_union.mp i.prop).resolve_left H⟩
  left_inv := by
    intro i
    cases i with
    | inl i =>
      change (if H : i.val ∈ S then (Sum.inl ⟨i.val,H⟩ : S⊕T)
        else Sum.inr ⟨i.val,False.elim (H i.prop)⟩) = Sum.inl i
      rw [dite_eq_left i.prop]
    | inr j =>
      have n : j.val ∉ S := fun p => (Finset.disjoint_left.mp h) p j.prop
      change (if H : j.val ∈ S then (Sum.inl ⟨j.val,H⟩ : S⊕T)
        else Sum.inr ⟨j.val,j.prop⟩) = Sum.inr j
      rw [dite_eq_right n]
  right_inv := by
    intro i
    by_cases p : i.val ∈ S
    · simp only [dite_eq_left p,Sum.elim_inl]
    simp only [dite_eq_right p,Sum.elim_inr]

theorem union_blocks (m : G → G → ℂ) (S T : Finset G) (h : Disjoint S T) :
    (block m (S∪T) (S∪T)).submatrix (unionEquiv S T h) (unionEquiv S T h) =
      fromBlocks (block m S S) (block m S T) (block m T S) (block m T T) := by
  ext i j
  cases i <;> cases j <;> rfl

private theorem trace_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℂ) (e : κ ≃ ι) :
    Matrix.trace (M.submatrix e e) = Matrix.trace M := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

private theorem trace_slope_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M D : Matrix ι ι ℂ) (e : κ ≃ ι) :
    Matrix.trace ((M.submatrix e e)⁻¹ * D.submatrix e e) = Matrix.trace (M⁻¹*D) := by
  rw [Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_submatrix]

/-- The two blocks are indexed by the original site subtypes. The
Schur complement and its tangent are both indexed by the newly added sites. -/
theorem union_trace_difference (m d : G → G → ℂ) (S T : Finset G) (h : Disjoint S T)
    (hA : IsUnit (block m S S)) (hM : IsUnit (block m (S∪T) (S∪T))) :
    IsUnit (schur (block m S S) (block m S T) (block m T S) (block m T T)) ∧
    Matrix.trace ((block m (S∪T) (S∪T))⁻¹ * block d (S∪T) (S∪T)) -
      Matrix.trace ((block m S S)⁻¹ * block d S S) =
      Matrix.trace ((schur (block m S S) (block m S T) (block m T S) (block m T T))⁻¹ *
        tangent (block m S S) (block m S T) (block m T S)
          (block d S S) (block d S T) (block d T S) (block d T T)) := by
  let e := unionEquiv S T h
  have H : IsUnit (fromBlocks (block m S S) (block m S T) (block m T S) (block m T T)) := by
    rw [← union_blocks m S T h]
    exact (Matrix.isUnit_submatrix_equiv e e).mpr hM
  refine ⟨unit_schur _ _ _ _ hA H,?_⟩
  have z := trace_difference _ _ _ _ (block d S S) (block d S T) (block d T S) (block d T T) hA H
  rw [← union_blocks m S T h,← union_blocks d S T h,trace_slope_submatrix] at z
  exact z

end Lattice.BlockSlope
