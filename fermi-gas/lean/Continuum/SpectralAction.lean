module

public import Continuum.DiagonalTrace
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Spectral action determined by an orthonormal eigenbasis

Coincident levels can be mixed by a unitary rotation. Characterizing
the action on every eigenspace makes the choice of basis immaterial.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap Module.End Submodule
open InnerProductSpace
namespace Continuum.SpectralAction

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {T B : H →L[ℂ] H} {f : ℝ → ℝ} {ι : Type v} {e : ι → ℝ}

def Represents (T : H →L[ℂ] H) (f : ℝ → ℝ) (B : H →L[ℂ] H) :=
  ∀ (t : ℝ) (x : H), T x = (t : ℂ) • x → B x = (f t : ℂ) • x

theorem orthogonal (s : T.IsSymmetric) {x y : H} {a t : ℝ}
    (p : T x = (a : ℂ) • x) (q : T y = (t : ℂ) • y) (h : a ≠ t) :
    ⟪x,y⟫_ℂ = 0 := by
  have v : ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ := s x y
  rw [p,q,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at v
  exact (mul_eq_mul_right_iff.mp v).resolve_left (fun k => h (Complex.ofReal_inj.mp k))

variable (b : HilbertBasis ι ℂ H) (a : ∀ i, T (b i) = (e i : ℂ) • b i)
include a

theorem represents [CompleteSpace H] (s : T.IsSymmetric)
    (h : Summable (fun i => f (e i))) :
    Represents T f (DiagonalTrace.series b (fun i => f (e i))) := by
  intro t x q
  refine (DiagonalTrace.action b h x).unique ?_
  refine ((b.hasSum_repr x).const_smul (f t : ℂ)).congr_fun fun i => ?_
  rw [b.repr_apply_apply]
  by_cases w : e i = t
  · rw [w]
  rw [orthogonal s (a i) q w,zero_smul,smul_zero,smul_zero]

theorem unique {A : H →L[ℂ] H} (p : Represents T f A) (q : Represents T f B) :
    A = B := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine ((b.hasSum_repr x).mapL A).unique ?_
  refine ((b.hasSum_repr x).mapL B).congr_fun fun i => ?_
  rw [map_smul,map_smul,p _ _ (a i),q _ _ (a i)]

end Continuum.SpectralAction
