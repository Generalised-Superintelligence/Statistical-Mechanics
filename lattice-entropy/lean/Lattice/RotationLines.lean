module

public import Lattice.RotationGroup

/-!
# Transitivity on unoriented lines by two reflections
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open scoped RealInnerProductSpace InnerProductSpace
open Lattice.RotationGroup
namespace Lattice.RotationLines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem realize (a : E ≃ₗᵢ[ℝ] E) (d : LinearMap.det a.toLinearMap = 1) :
    ∃ u : Rotation E, act u = a := by
  let v : Orth E := Unitary.linearIsometryEquiv.symm a
  have e : Unitary.linearIsometryEquiv v = a :=
    Unitary.linearIsometryEquiv.apply_symm_apply _
  have detv : determinant E v = 1 := by
    change LinearMap.det (Unitary.linearIsometryEquiv v).toLinearMap = 1
    rwa [e]
  exact ⟨⟨v,MonoidHom.mem_ker.mpr detv⟩,e⟩

theorem reflection {x : E} (h : x ≠ 0) :
    LinearMap.det (ℝ ∙ x)ᗮ.reflection.toLinearMap = -1 := by
  rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal,
    finrank_span_singleton h,pow_one]

theorem lines {x y : E} (nx : x ≠ 0) (r : ‖x‖ = ‖y‖) :
    ∃ u : Rotation E, act u x = y ∨ act u x = -y := by
  by_cases same : x = y
  · exact ⟨1,Or.inl same⟩
  let s := (ℝ ∙ x)ᗮ.reflection
  let t := (ℝ ∙ (x-y))ᗮ.reflection
  have h : LinearMap.det (s.trans t).toLinearMap = 1 := by
    change LinearMap.det (t.toLinearMap.comp s.toLinearMap) = 1
    rw [LinearMap.det_comp,show LinearMap.det t.toLinearMap = -1 from
      reflection (sub_ne_zero.mpr same),show LinearMap.det s.toLinearMap = -1 from reflection nx]
    norm_num
  obtain ⟨u,e⟩ := realize _ h
  refine ⟨u,Or.inr ?_⟩
  rw [e]
  change t (s x) = -y
  rw [show s x = -x from Submodule.reflection_orthogonalComplement_singleton_eq_neg x,
    map_neg,show t x = y from Submodule.reflection_sub r]

theorem proportional {x y : E} (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ (u : Rotation E) (a : ℝ), a ≠ 0 ∧ act u x = a • y := by
  let t := ‖x‖ / ‖y‖
  have pos : 0 < t := div_pos (norm_pos_iff.mpr nx) (norm_pos_iff.mpr ny)
  have eq : ‖x‖ = ‖t • y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ny)]
  obtain ⟨u,h|h⟩ := lines nx eq
  · exact ⟨u,t,pos.ne',h⟩
  · exact ⟨u,-t,neg_ne_zero.mpr pos.ne',by rw [neg_smul,h]⟩

#print axioms proportional

end Lattice.RotationLines
