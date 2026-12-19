module

public import Continuum.HilbertRows
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Summable nonnegative diagonal operators

We sum the rank-one expansion in operator norm. Parseval in a
second basis and Tonelli for nonnegative numbers show that the
complex diagonal series is independent of this basis.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap Module.End Submodule
open InnerProductSpace
namespace Continuum.DiagonalTrace

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*} {w : ι → ℝ} (b : HilbertBasis ι ℂ H)

def piece (w : ι → ℝ) (i : ι) := (w i : ℂ) • rankOne ℂ (b i) (b i)

def series (w : ι → ℝ) : H →L[ℂ] H := ∑' i, piece b w i

omit [CompleteSpace H] in
theorem norm (w : ι → ℝ) (i : ι) : ‖piece b w i‖ = |w i| := by
  rw [piece,norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_rankOne,
    b.orthonormal.norm_eq_one,mul_one,mul_one]

variable (h : Summable w)
include h

theorem converges : HasSum (piece b w) (series b w) :=
  (h.abs.of_norm_bounded (fun i => (norm b w i).le)).hasSum

theorem action (x : H) :
    HasSum (fun i => (w i : ℂ) • (⟪b i,x⟫_ℂ • b i)) (series b w x) := by
  have t := (converges b h).mapL (ContinuousLinearMap.apply ℂ H x)
  simpa only [apply_apply,piece,smul_apply,rankOne_apply] using t

theorem diagonal (x : H) :
    HasSum (fun i => Complex.ofReal (w i * ‖⟪b i,x⟫_ℂ‖^2)) ⟪x,series b w x⟫_ℂ := by
  refine ((action b h x).mapL (innerSL ℂ x)).congr_fun fun i => ?_
  rw [innerSL_apply_apply,inner_smul_right,inner_smul_right,← inner_conj_symm x (b i),
    RCLike.mul_conj,Complex.ofReal_mul,Complex.ofReal_pow]
  rfl

omit h [CompleteSpace H] in
theorem split (c : HilbertBasis κ ℂ H) (w : ι → ℝ) (i : ι) :
    HasSum (fun j => w i * ‖⟪b i,c j⟫_ℂ‖^2) (w i) := by
  simpa only [b.orthonormal.norm_eq_one,one_pow,mul_one] using
    (HilbertRows.parseval c (b i)).mul_left (w i)

omit [CompleteSpace H] in
theorem exchange (u : ∀ i, 0 ≤ w i) (c : HilbertBasis κ ℂ H) :
    HasSum (fun j => ∑' i, w i * ‖⟪b i,c j⟫_ℂ‖^2) (∑' i, w i) := by
  let F : ι × κ → ℝ := fun p => w p.1 * ‖⟪b p.1,c p.2⟫_ℂ‖^2
  have k (i : ι) : HasSum (fun j => F (i,j)) (w i) := split b c w i
  have p : Summable F := (summable_prod_of_nonneg
    (show 0 ≤ F from fun x => mul_nonneg (u x.1) (sq_nonneg _))).mpr
      ⟨fun i => (k i).summable,h.congr (fun i => (k i).tsum_eq.symm)⟩
  have v := p.prod_symm.prod.hasSum
  have l : (∑' j, ∑' i, F (i,j)) = ∑' i, w i := by
    rw [Summable.tsum_comm (f := fun i j => F (i,j)) p]
    exact tsum_congr fun i => (k i).tsum_eq
  rw [← l]
  exact v

theorem trace (u : ∀ i, 0 ≤ w i) (c : HilbertBasis κ ℂ H) :
    HasSum (fun j => ⟪c j,series b w (c j)⟫_ℂ) (Complex.ofReal (∑' i, w i)) := by
  refine ((exchange b h u c).mapL Complex.ofRealCLM).congr_fun fun j => ?_
  have r : Summable (fun i => w i * ‖⟪b i,c j⟫_ℂ‖^2) := by
    refine h.of_nonneg_of_le (fun i => mul_nonneg (u i) (sq_nonneg _)) (fun i => ?_)
    refine mul_le_of_le_one_right (u i) (pow_le_one₀ (norm_nonneg _) ?_)
    simpa only [b.orthonormal.norm_eq_one,c.orthonormal.norm_eq_one,mul_one] using
      norm_inner_le_norm (𝕜 := ℂ) (b i) (c j)
  exact (diagonal b h (c j)).unique (r.hasSum.mapL Complex.ofRealCLM)

end Continuum.DiagonalTrace
