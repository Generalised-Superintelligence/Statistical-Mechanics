module

public import Continuum.TraceWeight

/-!
# Absolute convergence and the two-sided trace formula
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
namespace Continuum.WeightExpansion

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {J : Type u} (b : HilbertBasis J ℂ H) (s : Spectrum A)

omit [CompleteSpace H] in
theorem square (T : H →L[ℂ] H) :
    Summable (fun p : s.I × J => s.level p.1 * ‖⟪T (s.basis p.1),b p.2⟫_ℂ‖^2) := by
  have r i := (HilbertRows.parseval b (T (s.basis i))).mul_left (s.level i)
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (s.positive p.1) (sq_nonneg _))).mpr
    ⟨fun i => (r i).summable,?_⟩
  have g : Summable (fun i => s.level i * ‖T (s.basis i)‖^2) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (s.positive i) (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_left ?_ (s.positive i)) (s.finite.mul_right (‖T‖^2))
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [s.basis.orthonormal.norm_eq_one,mul_one] using T.le_opNorm (s.basis i)) _
  exact g.congr fun i => (r i).tsum_eq.symm

def entry (L R : H →L[ℂ] H) (p : s.I × J) : ℂ :=
  (s.level p.1 : ℂ) * (⟪s.basis p.1,R (b p.2)⟫_ℂ * ⟪b p.2,L (s.basis p.1)⟫_ℂ)

theorem absolute (L R : H →L[ℂ] H) : Summable (entry b s L R) := by
  refine ((square b s (adjoint R)).add (square b s L)).of_norm_bounded fun p => ?_
  simp only [entry,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (s.positive _),
    adjoint_inner_left]
  rw [norm_inner_symm (b _),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (s.positive _)
  nlinarith only [sq_nonneg (‖⟪s.basis p.1,R (b p.2)⟫_ℂ‖ - ‖⟪L (s.basis p.1),b p.2⟫_ℂ‖),
    sq_nonneg ‖⟪s.basis p.1,R (b p.2)⟫_ℂ‖,sq_nonneg ‖⟪L (s.basis p.1),b p.2⟫_ℂ‖]

theorem row (L R : H →L[ℂ] H) (i : s.I) :
    HasSum (fun j => entry b s L R (i,j))
      ((s.level i : ℂ) * ⟪s.basis i,(R*L) (s.basis i)⟫_ℂ) := by
  have h := (b.hasSum_inner_mul_inner (adjoint R (s.basis i)) (L (s.basis i))).mul_left
      (s.level i : ℂ)
  simp only [adjoint_inner_left] at h
  exact h

theorem column (L R : H →L[ℂ] H) (j : J) :
    HasSum (fun i => entry b s L R (i,j)) ⟪b j,L (A (R (b j)))⟫_ℂ := by
  have h := ((DiagonalTrace.action s.basis s.finite (R (b j))).mapL L).mapL (innerSL ℂ (b j))
  rw [← s.operator] at h
  refine h.congr_fun fun i => ?_
  rw [entry,innerSL_apply_apply,map_smul,map_smul,inner_smul_right,inner_smul_right]

theorem represents : Represents A (pair s) := by
  intro J b L R
  have a := absolute b s L R
  have t := TraceWeight.value s (R*L)
  have v := a.prod_symm.prod.hasSum
  have e : (∑' j, ∑' i, entry b s L R (i,j)) = pair s (R*L) := by
    rw [Summable.tsum_comm (f := fun i j => entry b s L R (i,j)) a,← t.tsum_eq]
    exact tsum_congr fun i => (row b s L R i).tsum_eq
  rw [← e]
  exact v.congr_fun fun j => (column b s L R j).tsum_eq.symm

end Continuum.WeightExpansion
