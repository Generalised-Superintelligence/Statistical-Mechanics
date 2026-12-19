module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic

/-!
# The block Schur-complement identity for a first variation of a trace
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix Classical
namespace Lattice.BlockSlope

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def schur (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (F : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  F-C*A⁻¹*B

def tangent (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (DA : Matrix ι ι ℂ) (DB : Matrix ι κ ℂ) (DC : Matrix κ ι ℂ)
    (DF : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  DF-DC*A⁻¹*B+C*A⁻¹*DA*A⁻¹*B-C*A⁻¹*DB

theorem unit_schur (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (F : Matrix κ κ ℂ) (hA : IsUnit A) (hM : IsUnit (fromBlocks A B C F)) :
    IsUnit (schur A B C F) := by
  let := hA.invertible
  have w := (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁).mp hM
  simpa only [schur,Matrix.invOf_eq_nonsing_inv] using w

theorem inverse (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (F : Matrix κ κ ℂ) (hA : IsUnit A) (hM : IsUnit (fromBlocks A B C F)) :
    (fromBlocks A B C F)⁻¹ =
      fromBlocks (A⁻¹+A⁻¹*B*(schur A B C F)⁻¹*C*A⁻¹)
        (-(A⁻¹*B*(schur A B C F)⁻¹))
        (-((schur A B C F)⁻¹*C*A⁻¹)) (schur A B C F)⁻¹ := by
  let := hA.invertible
  let := hM.invertible
  have hS : IsUnit (F-C*⅟A*B) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact unit_schur A B C F hA hM
  let := hS.invertible
  have e := Matrix.invOf_fromBlocks₁₁_eq A B C F
  simpa only [schur,Matrix.invOf_eq_nonsing_inv] using e

omit [DecidableEq ι] [DecidableEq κ] in
private theorem trace_blocks (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (F : Matrix κ κ ℂ) :
    Matrix.trace (fromBlocks A B C F) = Matrix.trace A + Matrix.trace F := by
  simp [Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type]

/-- The difference of the two logarithmic trace slopes is exactly
the logarithmic trace slope of the Schur complement. -/
theorem trace_difference (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (F : Matrix κ κ ℂ) (DA : Matrix ι ι ℂ) (DB : Matrix ι κ ℂ) (DC : Matrix κ ι ℂ)
    (DF : Matrix κ κ ℂ) (hA : IsUnit A) (hM : IsUnit (fromBlocks A B C F)) :
    Matrix.trace ((fromBlocks A B C F)⁻¹ * fromBlocks DA DB DC DF) -
      Matrix.trace (A⁻¹*DA) =
      Matrix.trace ((schur A B C F)⁻¹ * tangent A B C DA DB DC DF) := by
  let S := schur A B C F
  have H₁ : Matrix.trace (A⁻¹*B*S⁻¹*C*A⁻¹*DA) =
      Matrix.trace (S⁻¹*(C*A⁻¹*DA*A⁻¹*B)) := by
    calc
      _ = Matrix.trace ((A⁻¹*B)*(S⁻¹*C*A⁻¹*DA)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S⁻¹*C*A⁻¹*DA)*(A⁻¹*B)) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have H₂ : Matrix.trace (A⁻¹*B*S⁻¹*DC) = Matrix.trace (S⁻¹*(DC*A⁻¹*B)) := by
    calc
      _ = Matrix.trace ((A⁻¹*B)*(S⁻¹*DC)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S⁻¹*DC)*(A⁻¹*B)) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have H₃ : Matrix.trace (S⁻¹*C*A⁻¹*DB) = Matrix.trace (S⁻¹*(C*A⁻¹*DB)) := by
    simp only [Matrix.mul_assoc]
  rw [inverse A B C F hA hM,Matrix.fromBlocks_multiply,trace_blocks]
  change Matrix.trace ((A⁻¹+A⁻¹*B*S⁻¹*C*A⁻¹)*DA+(-(A⁻¹*B*S⁻¹))*DC) +
      Matrix.trace ((-(S⁻¹*C*A⁻¹))*DB+S⁻¹*DF)-Matrix.trace (A⁻¹*DA) =
        Matrix.trace (S⁻¹*tangent A B C DA DB DC DF)
  simp only [Matrix.add_mul,Matrix.neg_mul,Matrix.trace_add,Matrix.trace_neg,
    H₁,H₂,H₃,tangent,Matrix.mul_sub,Matrix.mul_add,Matrix.trace_sub]
  abel

def schurOf (M : Matrix (ι⊕κ) (ι⊕κ) ℂ) : Matrix κ κ ℂ :=
  schur M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂

def tangentOf (M D : Matrix (ι⊕κ) (ι⊕κ) ℂ) : Matrix κ κ ℂ :=
  tangent M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁
    D.toBlocks₁₁ D.toBlocks₁₂ D.toBlocks₂₁ D.toBlocks₂₂

theorem matrix_trace_difference (M D : Matrix (ι⊕κ) (ι⊕κ) ℂ)
    (hA : IsUnit M.toBlocks₁₁) (hM : IsUnit M) :
    IsUnit (schurOf M) ∧
      Matrix.trace (M⁻¹*D)-Matrix.trace ((M.toBlocks₁₁)⁻¹*D.toBlocks₁₁) =
        Matrix.trace ((schurOf M)⁻¹*tangentOf M D) := by
  have h : IsUnit (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) := by
    rwa [fromBlocks_toBlocks]
  refine ⟨unit_schur _ _ _ _ hA h,?_⟩
  have z := trace_difference _ _ _ _ D.toBlocks₁₁ D.toBlocks₁₂ D.toBlocks₂₁ D.toBlocks₂₂ hA h
  rwa [fromBlocks_toBlocks,fromBlocks_toBlocks] at z

end Lattice.BlockSlope
