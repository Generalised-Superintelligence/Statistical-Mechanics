module

public import Continuum.Mixer

/-!
# Spectral sums under changes of Hilbert coordinates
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
open Continuum.OrthogonalJoin (embed)
open WithLp
open Continuum.Copies (Pair left right block)
open Continuum.Mixer (turn UnitaryMap)
namespace Continuum.UnitaryTrace

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U A : H →L[ℂ] H}

theorem transport {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {V : H →L[ℂ] E} (d : ∀ x y, ⟪V x,V y⟫_ℂ = ⟪x,y⟫_ℂ) (s : Spectrum A) (p : RankShift.Admissible s) :
    ∃ w : Spectrum (embed V A), RankShift.Admissible w ∧
      ∀ f : ℝ → ℝ, f 0 = 0 → (∑' i, f (w.level i)) = ∑' i, f (s.level i) := by
  have o : Orthonormal ℂ (V ∘ s.basis) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Function.comp_apply,Function.comp_apply,d]
    exact orthonormal_iff_ite.mp s.basis.orthonormal i j
  exact AmbientTrace.complete (OrthogonalJoin.compact s V) (OrthogonalJoin.symmetric s V)
    o (RankShift.levels s p) p.light (OrthogonalJoin.expansion s V)

theorem paired (d : UnitaryMap (H := Pair H) (turn U))
    {B : H →L[ℂ] H} (s : Spectrum A) (t : Spectrum B)
    (p : RankShift.Admissible s) (q : RankShift.Admissible t) :
    ∃ w : Spectrum (embed (turn U) (block A B)), RankShift.Admissible w ∧
      ∀ f : ℝ → ℝ, f 0 = 0 → Summable (fun i => f (s.level i)) →
        Summable (fun i => f (t.level i)) →
        (∑' i, f (w.level i)) = (∑' i, f (s.level i)) + ∑' i, f (t.level i) := by
  obtain ⟨v,a,h⟩ := Copies.spectrum s t p q
  obtain ⟨w,b,j⟩ := transport (Mixer.unit_inner d) v a
  exact ⟨w,b,fun f z x y => (j f z).trans (h f z x y)⟩

end Continuum.UnitaryTrace
