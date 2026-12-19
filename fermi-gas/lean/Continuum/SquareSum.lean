module

public import Continuum.TraceForm

/-!
# Square summability of the columns of an operator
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
namespace Continuum.SquareSum

universe u
variable {H G : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
variable {I J : Type u} {L : H →L[ℂ] G} {R : G →L[ℂ] H}

def Finite (L : H →L[ℂ] G) : Prop :=
  ∀ {I : Type u} (b : HilbertBasis I ℂ H), Summable fun i => ‖L (b i)‖^2

omit [CompleteSpace H] [CompleteSpace G] in
theorem matrix (b : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ G)
    (h : Summable fun i => ‖L (b i)‖^2) :
    Summable fun p : I × J => ‖⟪L (b p.1),c p.2⟫_ℂ‖^2 :=
  (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun i => (HilbertRows.parseval c (L (b i))).summable,
      h.congr fun i => (HilbertRows.parseval c (L (b i))).tsum_eq.symm⟩

theorem dual (b : HilbertBasis I ℂ H)
    (h : Summable fun i => ‖L (b i)‖^2) : Finite (adjoint L) := by
  intro J c
  refine (matrix b c h).prod_symm.prod.congr fun j => ?_
  refine Eq.trans (tsum_congr fun i => ?_) (HilbertRows.parseval b (adjoint L (c j))).tsum_eq
  change ‖⟪L (b i),c j⟫_ℂ‖^2 = _
  rw [adjoint_inner_left,norm_inner_symm]

theorem star (h : Finite L) : Finite (adjoint L) := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ H
  exact dual b (h b)

theorem from_basis (b : HilbertBasis I ℂ H)
    (h : Summable fun i => ‖L (b i)‖^2) : Finite L := by
  have e : Finite (adjoint (adjoint L)) := star (dual b h)
  rwa [adjoint_adjoint] at e

omit [CompleteSpace H] [CompleteSpace G] [CompleteSpace U] in
theorem left (T : G →L[ℂ] U) (h : Finite L) : Finite (T ∘L L) := by
  intro I b
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ ((h b).mul_left (‖T‖^2))
  intro i
  rw [comp_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _

theorem right (T : U →L[ℂ] H) (h : Finite L) : Finite (L ∘L T) := by
  have e : Finite (adjoint (adjoint T ∘L adjoint L)) :=
    star (left (adjoint T) (star h))
  rwa [adjoint_comp,adjoint_adjoint,adjoint_adjoint] at e

theorem from_gram (s : Spectrum (adjoint L ∘L L)) : Finite L := by
  intro I b
  refine (s.trace b).summable.congr fun i => ?_
  rw [quad,comp_apply,adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

end Continuum.SquareSum
