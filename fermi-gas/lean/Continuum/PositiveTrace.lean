module

public import Continuum.GramSeries

/-!
# Trace, quadratic form and positive perturbations in arbitrary dimension
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
namespace Continuum.PositiveTrace

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}

/-- A compact positive operator together with a summable spectral resolution.
The basis may include a kernel of arbitrary dimension. -/
structure Spectrum (A : H →L[ℂ] H) where
  I : Type u
  basis : HilbertBasis I ℂ H
  level : I → ℝ
  positive : ∀ i, 0 ≤ level i
  finite : Summable level
  eigen : ∀ i, A (basis i) = (level i : ℂ) • basis i
  compact : IsCompactOperator A
  symm : A.IsSymmetric

namespace Spectrum

variable (s : Spectrum A)
def total := ∑' i, s.level i

theorem operator : A = DiagonalTrace.series s.basis s.level := by
  apply ContinuousLinearMap.ext
  intro x
  refine ((s.basis.hasSum_repr x).mapL A).unique ?_
  refine (DiagonalTrace.action _ s.finite x).congr_fun fun i => ?_
  rw [s.basis.repr_apply_apply,map_smul,s.eigen,smul_comm]

theorem form (x : H) :
    HasSum (fun i => s.level i * ‖⟪s.basis i,x⟫_ℂ‖^2) (quad A x) := by
  have t := (DiagonalTrace.diagonal s.basis s.finite x).mapL Complex.reCLM
  rw [← s.operator] at t
  exact t

include s in
theorem nonneg (x : H) : 0 ≤ quad A x :=
  HasSum.nonneg (fun i => mul_nonneg (s.positive i) (sq_nonneg _)) (s.form x)

theorem trace {ι : Type*} (b : HilbertBasis ι ℂ H) :
    HasSum (fun i => quad A (b i)) s.total := by
  have t := (DiagonalTrace.trace s.basis s.finite s.positive b).mapL Complex.reCLM
  rw [← s.operator] at t
  exact t

theorem unique (t : Spectrum A) : s.total = t.total :=
  (s.trace t.basis).unique (t.trace t.basis)

end Spectrum

theorem construct {r : ℝ} (c : IsCompactOperator A) (s : A.IsSymmetric)
    (p : ∀ x, 0 ≤ quad A x)
    (d : ∀ {I : Type u} (b : HilbertBasis I ℂ H), HasSum (fun i => quad A (b i)) r) :
    ∃ t : Spectrum A, t.total = r := by
  obtain ⟨I,b,e,w⟩ := Diagonalization.basis c s
  let z (i : I) := quad A (b i)
  have t (i : I) : e i = (z i:ℂ) := by
    have v := s (b i) (b i)
    change ⟪A (b i),b i⟫_ℂ = ⟪b i,A (b i)⟫_ℂ at v
    have h : ⟪b i,A (b i)⟫_ℂ = e i := by
      rw [w,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one,
        RCLike.ofReal_one,one_pow,mul_one]
    rw [← inner_conj_symm (𝕜 := ℂ) (A (b i)) (b i),h] at v
    unfold z quad
    rw [h]
    exact (RCLike.conj_eq_iff_re.mp v).symm
  exact ⟨⟨I,b,z,fun i => p _,(d b).summable,fun i => by rw [w,t],c,s⟩,(d b).tsum_eq⟩

theorem add {ι : Type*} {v : ι → H} (s : Spectrum A) (p : Summable (mass v)) :
    ∃ t : Spectrum (A + GramSeries.op v), t.total = s.total + ∑' i, mass v i := by
  have e (x : H) : quad (A+GramSeries.op v) x = quad A x + quad (GramSeries.op v) x := by
    rw [quad,add_apply,inner_add_right,Complex.add_re]
    rfl
  refine construct (s.compact.add (GramSeries.compact p)) (s.symm.add (GramSeries.symmetric p))
    (fun x => by rw [e]; exact add_nonneg (s.nonneg x) (GramSeries.positive p x)) ?_
  intro I b
  exact ((s.trace b).add (GramSeries.trace p b)).congr_fun fun i => e _

end Continuum.PositiveTrace
