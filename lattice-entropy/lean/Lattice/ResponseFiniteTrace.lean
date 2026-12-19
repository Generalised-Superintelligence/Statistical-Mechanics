module

public import Lattice.ResponseFinite

/-!
# The finite Schur trace identity in infinite-operator coordinates
-/

@[expose] public section
noncomputable section
open scoped Classical InnerProductSpace
open Lattice.LayerFactor Lattice.LayerSchur Lattice.LayerResponse
namespace Lattice.ResponseFinite

variable {G : Type*} [DecidableEq G]

theorem sandwich (S E F : Finset G) (A U V : Operator G)
    (h : IsUnit (diagonal (P S) A)) :
    BlockSlope.block (entry (U*middle (P S) A*V)) E F =
      BlockSlope.block (entry U) E S * (restrict S A)⁻¹ * BlockSlope.block (entry V) S F := by
  let R := middle (P S) A
  have p : U*R*V = U*P S*R*P S*V := by
    calc
      _ = U*(P S*R*P S)*V := by rw [middle_left,middle_right]
      _ = _ := by simp only [mul_assoc]
  rw [← restrict_middle S A h]
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  change entry (U*R*V) i.val j.val =
    ∑ k : S, (∑ l : S, entry U i.val l.val * entry R l.val k.val) * entry V k.val j.val
  rw [p,mask_product]
  simp_rw [mask_product]

theorem restrict_schur (S E : Finset G) (A : Operator G)
    (h : IsUnit (diagonal (P S) A)) :
    restrict E (Schur (P S) A) =
      BlockSlope.schur (restrict S A) (BlockSlope.block (entry A) S E)
        (BlockSlope.block (entry A) E S) (restrict E A) := by
  rw [LayerResponse.formula,restrict_sub]
  change restrict E A - BlockSlope.block (entry (A*middle (P S) A*A)) E E = _
  rw [sandwich S E E A A A h]
  rfl

theorem restrict_tangent (S E : Finset G) (A D : Operator G)
    (h : IsUnit (diagonal (P S) A)) :
    restrict E (LayerResponse.tangent (P S) A D) =
      BlockSlope.tangent (restrict S A) (BlockSlope.block (entry A) S E)
        (BlockSlope.block (entry A) E S) (restrict S D)
        (BlockSlope.block (entry D) S E) (BlockSlope.block (entry D) E S) (restrict E D) := by
  let R := middle (P S) A
  change restrict E (D-D*R*A+A*R*D*R*A-A*R*D) = _
  rw [restrict_sub,restrict_add,restrict_sub]
  change restrict E D - BlockSlope.block (entry (D*R*A)) E E +
    BlockSlope.block (entry (A*R*D*R*A)) E E -
    BlockSlope.block (entry (A*R*D)) E E = _
  rw [sandwich S E E A D A h,sandwich S E E A (A*R*D) A h,
    sandwich S E S A A D h,sandwich S E E A A D h]
  rfl

/-- The finite trace of the eliminated block is the difference
between the two finite logarithmic trace slopes. -/
theorem trace_difference (S E : Finset G) (d : Disjoint S E) (A D : Operator G)
    (h : IsUnit (diagonal (P S) A))
    (hA : IsUnit (restrict S A)) (hU : IsUnit (restrict (S∪E) A)) :
    IsUnit (restrict E (Schur (P S) A)) ∧
      Matrix.trace ((restrict (S∪E) A)⁻¹ * restrict (S∪E) D) -
        Matrix.trace ((restrict S A)⁻¹ * restrict S D) =
      Matrix.trace ((restrict E (Schur (P S) A))⁻¹ *
        restrict E (LayerResponse.tangent (P S) A D)) := by
  rw [restrict_schur S E A h,restrict_tangent S E A D h]
  exact BlockSlope.union_trace_difference (entry A) (entry D) S E d hA hU

end Lattice.ResponseFinite
