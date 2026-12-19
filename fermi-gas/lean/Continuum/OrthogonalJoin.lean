module

public import Continuum.AmbientTrace

/-!
# Trace additivity on two isometric, mutually orthogonal copies
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
open Continuum.SpectrumCount (Light)
namespace Continuum.OrthogonalJoin

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {L : G →L[ℂ] G} {N : F →L[ℂ] F}

def embed (U : G →L[ℂ] H) (L : G →L[ℂ] G) := U ∘L L ∘L adjoint U

theorem compact (s : Spectrum L) (U : G →L[ℂ] H) : IsCompactOperator (embed U L) :=
  (s.compact.comp_clm (adjoint U)).clm_comp U

theorem symmetric (s : Spectrum L) (U : G →L[ℂ] H) : (embed U L).IsSymmetric := by
  intro x y
  change ⟪U (L (adjoint U x)),y⟫_ℂ = ⟪x,U (L (adjoint U y))⟫_ℂ
  rw [← adjoint_inner_right U,← adjoint_inner_left U]
  exact s.symm _ _

theorem expansion (s : Spectrum L) (U : G →L[ℂ] H) (x : H) :
    HasSum (fun i => (s.level i:ℂ) • (⟪U (s.basis i),x⟫_ℂ • U (s.basis i))) (embed U L x) := by
  have p := (DiagonalTrace.action s.basis s.finite (adjoint U x)).mapL U
  rw [← s.operator] at p
  refine p.congr_fun fun i => ?_
  rw [map_smul,map_smul,adjoint_inner_right]

variable (s : Spectrum L) (t : Spectrum N) (U : G →L[ℂ] H) (V : F →L[ℂ] H)

omit [CompleteSpace H] [CompleteSpace G] [CompleteSpace F] in
theorem pair (a : ∀ x y, ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ) (b : ∀ x y, ⟪V x,V y⟫_ℂ = ⟪x,y⟫_ℂ)
    (h : ∀ x y, ⟪U x,V y⟫_ℂ = 0) :
    Orthonormal ℂ (Sum.elim (U ∘ s.basis) (V ∘ t.basis)) := by
  rw [orthonormal_iff_ite]
  rintro (i|i) (j|j)
  · simp only [Sum.elim_inl,Function.comp_apply,a,orthonormal_iff_ite.mp s.basis.orthonormal,
      Sum.inl.injEq]
  · simp [h]
  · rw [← inner_conj_symm]
    simp [h]
  simp only [Sum.elim_inr,Function.comp_apply,b,orthonormal_iff_ite.mp t.basis.orthonormal,
    Sum.inr.injEq]

theorem add (p : RankShift.Admissible s) (q : RankShift.Admissible t)
    (a : ∀ x y, ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ) (b : ∀ x y, ⟪V x,V y⟫_ℂ = ⟪x,y⟫_ℂ)
    (h : ∀ x y, ⟪U x,V y⟫_ℂ = 0) :
    ∃ w : Spectrum (embed U L + embed V N), RankShift.Admissible w ∧
      ∀ f : ℝ → ℝ, f 0 = 0 → Summable (fun i => f (s.level i)) →
        Summable (fun i => f (t.level i)) →
        (∑' i, f (w.level i)) = (∑' i, f (s.level i)) + ∑' i, f (t.level i) := by
  let v := Sum.elim s.level t.level
  have h₁ (i : s.I ⊕ t.I) : v i ∈ Icc (0:ℝ) 1 := by
    cases i with
    | inl i => exact RankShift.levels s p i
    | inr i => exact RankShift.levels t q i
  have h₂ : Light v := fun r k => Summable.sum _ (p.light r k) (q.light r k)
  obtain ⟨w,g,r⟩ := AmbientTrace.complete ((compact s U).add (compact t V))
    ((symmetric s U).add (symmetric t V)) (pair s t U V a b h) h₁ h₂
    (fun x => by rw [add_apply]; exact HasSum.sum (expansion s U x) (expansion t V x))
  refine ⟨w,g,?_⟩
  intro f z m n
  rw [r f z]
  exact Summable.tsum_sum (f := fun i => f (v i)) m n

end Continuum.OrthogonalJoin
