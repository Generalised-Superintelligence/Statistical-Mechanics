module

public import Continuum.CompressionPair

/-!
# Compression and commutation for sums of three masks
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.TraceForm (Has)
open Continuum.TraceDefect (Diagonal Cross defect)
open Continuum.DressedProjection (Solves Separates left right)
open Continuum.CompressionPair (pull)
namespace Continuum.CompressionAlgebra

universe u
variable {H G : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {T : G →L[ℂ] H} {X Y V : H →L[ℂ] H} {R : G →L[ℂ] G}

variable {J : Type u} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

theorem transport {I : J →L[ℂ] H} {U : G →L[ℂ] J}
    (i : adjoint I ∘L T = U) (k : I ∘L adjoint I = X) :
    pull T X = adjoint U ∘L U := by
  rw [← i,adjoint_comp,adjoint_adjoint,← k]
  rfl

omit [CompleteSpace H] in
theorem commutation {Z M : H →L[ℂ] H} (p : M*X = X*M) (q : M*Y = Y*M) (r : M*Z = Z*M)
    (z u v : ℝ) :
    M * (z • (u • X + (v • Y+Z))) = (z • (u • X + (v • Y+Z))) * M := by
  simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,p,q,r]

theorem weights (T : G →L[ℂ] H) (X Y Z : H →L[ℂ] H) (z u v : ℝ) :
    pull T (z • (u • X + (v • Y+Z))) =
      z • (u • pull T X + (v • pull T Y + pull T Z)) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [pull,comp_apply,add_apply,smul_apply,map_add,map_smul_of_tower]

end Continuum.CompressionAlgebra
