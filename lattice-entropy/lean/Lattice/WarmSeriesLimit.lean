module

public import Lattice.WarmSeriesLimitCore
public import Lattice.WarmCosine

/-! Relative Rényi entropy traces survive finite-window exhaustion as
long as the centered occupation operator remains strictly contractive. -/

@[expose] public section
noncomputable section
open Filter Topology ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace lp
open Continuum.TraceWeight (Represents)
open Continuum.Renyi (entropy)
open Lattice.SiteMask Lattice.WarmCut Lattice.WarmTrace
namespace Lattice.WarmSeriesLimit

universe u
variable {G : Type u}

theorem entropy_relative (E : Finset G) (X : Operator G) (U : ℕ → Finset G)
    (hU : ∀ i, ∀ᶠ n in atTop, i ∈ U n) (hX : IsSelfAdjoint X)
    {ρ : ℝ} (hnorm : ‖X‖ ≤ ρ) (hρ : ρ < 1) {α : ℝ} (hα : 0 < α) :
    ∃ W : Weight (Space G), ∃ Wn : ℕ → Weight (Space G),
      Represents (relative (entropy α) E X) W ∧
      (∀ n, Represents (relative (entropy α) E (trim (U n : Set G) X)) (Wn n)) ∧
      Tendsto (fun n => Wn n 1) atTop (𝓝 (W 1)) := by
  obtain ⟨c,hc,hs⟩ := WarmCosine.entropy_expansion α hα ρ ((norm_nonneg X).trans hnorm) hρ
  exact trace_limit E X U hU hX hnorm hρ.le c (entropy α) hc hs

/-- Direct functional-calculus statement of the exhaustion identity. -/
theorem entropy (E : Finset G) (X : Operator G) (U : ℕ → Finset G)
    (hU : ∀ i, ∀ᶠ n in atTop, i ∈ U n) (hX : IsSelfAdjoint X)
    {ρ : ℝ} (hnorm : ‖X‖ ≤ ρ) (hρ : ρ < 1) {α : ℝ} (hα : 0 < α) :
    ∃ W : Weight (Space G), ∃ Wn : ℕ → Weight (Space G),
      Represents (cfc (Continuum.Renyi.entropy α) ((2:ℝ)⁻¹ • (1+splitAt E X)) -
        cfc (Continuum.Renyi.entropy α) ((2:ℝ)⁻¹ • (1+X))) W ∧
      (∀ n, Represents
        (cfc (Continuum.Renyi.entropy α) ((2:ℝ)⁻¹ • (1+splitAt E (trim (U n : Set G) X))) -
          cfc (Continuum.Renyi.entropy α) ((2:ℝ)⁻¹ • (1+trim (U n : Set G) X))) (Wn n)) ∧
      Tendsto (fun n => Wn n 1) atTop (𝓝 (W 1)) := by
  simpa only [relative] using entropy_relative E X U hU hX hnorm hρ hα

/-- The limit is independent of the choices of the representing weights. -/
theorem entropy_tendsto (E : Finset G) (X : Operator G) (U : ℕ → Finset G)
    (hU : ∀ i, ∀ᶠ n in atTop, i ∈ U n) (hX : IsSelfAdjoint X)
    {ρ : ℝ} (hnorm : ‖X‖ ≤ ρ) (hρ : ρ < 1) {α : ℝ} (hα : 0 < α)
    {W : Weight (Space G)} {Wn : ℕ → Weight (Space G)}
    (hW : Represents (relative (Continuum.Renyi.entropy α) E X) W)
    (hWn : ∀ n, Represents (relative (Continuum.Renyi.entropy α) E (trim (U n : Set G) X)) (Wn n)) :
    Tendsto (fun n => Wn n 1) atTop (𝓝 (W 1)) := by
  obtain ⟨F,Fn,hF,hFn,lim⟩ := entropy_relative E X U hU hX hnorm hρ hα
  have e : W = F := Continuum.TraceWeight.unique hW hF
  have en : Wn = Fn := funext (fun n => Continuum.TraceWeight.unique (hWn n) (hFn n))
  rw [e,en]
  exact lim

#print axioms entropy
#print axioms entropy_tendsto

end Lattice.WarmSeriesLimit
