module

public import Continuum.TraceWeight
public import Continuum.SquareFTC
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Directional derivatives of the inverse on a Hilbert space
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.SquareFTC (unit)
namespace Continuum.ResolventPath

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {F G : (H →L[ℂ] H) →L[ℂ] ℂ}

def res (V : H →L[ℂ] H) := Ring.inverse (1+V)

theorem regular {X : Type*} [TopologicalSpace X] {s : Set X} {p : X → H →L[ℂ] H}
    (c : ContinuousOn p s) (h : ∀ x ∈ s, IsUnit (1+p x)) :
    ContinuousOn (fun x => res (p x)) s := by
  intro x hx
  have d : ContinuousAt Ring.inverse (1+p x) := (hasFDerivAt_ringInverse (𝕜 := ℝ) (h x hx).unit).continuousAt
  have e : ContinuousWithinAt (fun y => 1+p y) s x := continuousWithinAt_const.add (c x hx)
  exact d.tendsto.comp e

theorem derivative {x : ℝ} {p : ℝ → H →L[ℂ] H} (d : HasDerivAt p B x)
    (h : IsUnit (1+p x)) :
    HasDerivAt (fun t => res (p t)) (-(res (p x) * B * res (p x))) x := by
  have u : HasFDerivAt Ring.inverse
      (-mulLeftRight ℝ (H →L[ℂ] H) (res (p x)) (res (p x))) (1+p x) := by
    have k := hasFDerivAt_ringInverse (𝕜 := ℝ) h.unit
    rw [res,← h.unit_spec,Ring.inverse_unit]
    exact k
  exact u.comp_hasDerivAt x (d.const_add 1)

omit [CompleteSpace H] in
theorem linear (F : (H →L[ℂ] H) →L[ℂ] ℂ) {p : ℝ → H →L[ℂ] H} {x : ℝ}
    (h : HasDerivAt p B x) : HasDerivAt (fun t => F (p t)) (F B) x :=
  (F.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x h

theorem line (F : (H →L[ℂ] H) →L[ℂ] ℂ) {p : ℝ → H →L[ℂ] H} {x : ℝ}
    (d : HasDerivAt p B x) (h : IsUnit (1+p x)) :
    HasDerivAt (fun t => F (res (p t))) (-F (res (p x) * B * res (p x))) x := by
  simpa only [map_neg] using linear F (derivative d h)

omit [CompleteSpace H] in
theorem affine (A B : H →L[ℂ] H) (x : ℝ) : HasDerivAt (fun t : ℝ => t • A+B) A x := by
  simpa only [one_smul] using ((hasDerivAt_id' x).smul_const A).add_const B

theorem cont (F : (H →L[ℂ] H) →L[ℂ] ℂ) {p : ℝ → H →L[ℂ] H}
    (c : ContinuousOn p unit) (h : ∀ x ∈ unit, IsUnit (1+p x)) :
    ContinuousOn (fun t => F (res (p t))) unit :=
  F.continuous.comp_continuousOn (regular c h)

end Continuum.ResolventPath
