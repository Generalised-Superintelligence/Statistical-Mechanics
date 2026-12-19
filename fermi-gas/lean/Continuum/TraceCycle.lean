module

public import Continuum.SquareSum

/-!
# Cyclicity for two Hilbert–Schmidt factors on different spaces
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
open Continuum.SquareSum (Finite)
namespace Continuum.TraceCycle

universe u
variable {H G : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
variable {I J : Type u} {L : H →L[ℂ] G} {R : G →L[ℂ] H}

def entry (b : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ G)
    (L : H →L[ℂ] G) (R : G →L[ℂ] H) (p : I × J) :=
  ⟪b p.1,R (c p.2)⟫_ℂ * ⟪c p.2,L (b p.1)⟫_ℂ

omit [CompleteSpace H] [CompleteSpace G] in
theorem absolute (b : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ G)
    (p : Finite L) (q : Finite R) : Summable (entry b c L R) := by
  have k := (SquareSum.matrix b c (p b)).add (SquareSum.matrix c b (q c)).prod_symm
  refine k.of_norm_bounded ?_
  rintro ⟨i,j⟩
  change ‖⟪b i,R (c j)⟫_ℂ * ⟪c j,L (b i)⟫_ℂ‖ ≤
    ‖⟪L (b i),c j⟫_ℂ‖^2 + ‖⟪R (c j),b i⟫_ℂ‖^2
  rw [norm_mul,norm_inner_symm (b i),norm_inner_symm (c j)]
  nlinarith only [sq_nonneg (‖⟪R (c j),b i⟫_ℂ‖ - ‖⟪L (b i),c j⟫_ℂ‖),
    sq_nonneg ‖⟪R (c j),b i⟫_ℂ‖,sq_nonneg ‖⟪L (b i),c j⟫_ℂ‖]

theorem row (b : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ G)
    (L : H →L[ℂ] G) (R : G →L[ℂ] H) (i : I) :
    HasSum (fun j => entry b c L R (i,j)) ⟪b i,R (L (b i))⟫_ℂ := by
  have e := c.hasSum_inner_mul_inner (adjoint R (b i)) (L (b i))
  simp only [adjoint_inner_left] at e
  exact e

theorem cycle (p : Finite L) (q : Finite R) {s : ℂ} (h : Has (R ∘L L) s) :
    Has (L ∘L R) s := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ H
  intro J c
  have k := absolute b c p q
  have d (j : J) : HasSum (fun i => entry b c L R (i,j)) ⟪c j,L (R (c j))⟫_ℂ :=
    (row c b R L j).congr_fun fun i => mul_comm _ _
  have e : (∑' j, ∑' i, entry b c L R (i,j)) = s := by
    rw [Summable.tsum_comm (f := fun i j => entry b c L R (i,j)) k,← (h b).tsum_eq]
    exact tsum_congr fun i => (row b c L R i).tsum_eq
  rw [← e]
  exact k.prod_symm.prod.hasSum.congr_fun fun j => (d j).tsum_eq.symm

end Continuum.TraceCycle
