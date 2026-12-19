module

public import Lattice.WarmFiniteSeriesScalar
public import Lattice.WarmFinite
public import Lattice.WarmCosine
public import Lattice.WarmCutRank
public import Lattice.WarmSeriesLimitCore

@[expose] public section

noncomputable section
open Filter Topology MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace lp ComplexConjugate Lattice.WarmSeriesLimit
open Polynomial Polynomial.Chebyshev
open Lattice.Symbol Lattice.WarmCut
open Continuum.TraceWeight (Represents)
open Continuum.RankBound (Cost)
open Continuum.Renyi (entropy)

namespace Lattice.WarmFiniteSeries

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

/-- The Chebyshev trace series for the split finite window agrees with
the three finite spectral traces of the same scalar function. -/
theorem identity_of_series (ha : Occupation a) (E U : Finset (d → ℤ)) (hEU : E ⊆ U)
    {ρ : ℝ} (hρ : ρ ≤ 1) (gap : ∀ t, |2*a t-1| ≤ ρ)
    (c : ℕ → ℝ) (f : ℝ → ℝ)
    (hc : Summable fun n => |c n| * ((n:ℝ)+1)^2)
    (hs : ∀ x, |x| ≤ ρ →
      HasSum (fun n : ℕ => c n * (T ℝ (n:ℤ)).eval x) (f ((1+x)/2)))
    {F : Operator (d → ℤ) →L[ℂ] ℂ}
    (hF : Represents
      (cfc f ((2:ℝ)⁻¹ • (1 + splitAt E (trim (U : Set (d → ℤ)) (center ha)))) -
        cfc f ((2:ℝ)⁻¹ • (1 + trim (U : Set (d → ℤ)) (center ha)))) F) :
    F 1 = ((SiteTrace.trace ha f E + SiteTrace.trace ha f (U \ E) -
      SiteTrace.trace ha f U : ℝ):ℂ) := by
  let B := trim (U : Set (d → ℤ)) (center ha)
  let A := splitAt E B
  have hρ₀ : 0 ≤ ρ := (abs_nonneg _).trans (gap 0)
  have hX := center_selfAdjoint ha
  have hb : IsSelfAdjoint B := trim_selfAdjoint _ hX
  have hA : IsSelfAdjoint A := split_selfAdjoint E hb
  have nb : ‖B‖ ≤ ρ := trim_bound _ _ (center_bound ha hρ₀ gap)
  have na : ‖A‖ ≤ ρ := split_bound E B nb
  have hcost : Cost (A-B) 1 (2*(E.card:ℝ)) := split_cost E B (nb.trans hρ)
  obtain ⟨F₀,rep,g,hg,perterm⟩ :=
    WarmAssemble.trace_series hA hb hρ na nb hcost c f hc hs
  let p := fun n : ℕ => T ℝ (n:ℤ)
  let finite := fun n : ℕ => (c n:ℂ) *
    ((SiteTrace.trace ha (fun s => (p n).eval (2*s-1)) E +
      SiteTrace.trace ha (fun s => (p n).eval (2*s-1)) (U \ E) -
      SiteTrace.trace ha (fun s => (p n).eval (2*s-1)) U : ℝ):ℂ)
  have hterm (n : ℕ) : g n = finite n := by
    obtain ⟨_,W,hW,e⟩ := perterm n
    have hdiag := WarmFinite.trace_identity ha E U hEU (p n) hW
    rw [e,hdiag]
  have hspectral := three_trace_series ha E U c f hs
    (WarmFinite.spectral_interval ha hρ₀ gap)
  have hs' : HasSum g
      ((SiteTrace.trace ha f E + SiteTrace.trace ha f (U \ E) -
        SiteTrace.trace ha f U : ℝ):ℂ) :=
    hspectral.congr_fun hterm
  rw [Continuum.TraceWeight.unique hF rep]
  exact hg.unique hs'

/-- The full finite-temperature entropy identity for every positive
Rényi order, with a uniform gap from the occupation endpoints. Any
representing trace weight of the split CFC difference gives the
ordinary finite three-trace combination. -/
theorem entropy_identity (ha : Occupation a) (E U : Finset (d → ℤ)) (hEU : E ⊆ U)
    {α ρ : ℝ} (hα : 0 < α) (hρ : ρ < 1)
    (gap : ∀ t, |2*a t-1| ≤ ρ)
    {F : Operator (d → ℤ) →L[ℂ] ℂ}
    (hF : Represents
      (cfc (entropy α) ((2:ℝ)⁻¹ • (1 + splitAt E (trim (U : Set (d → ℤ)) (center ha)))) -
        cfc (entropy α) ((2:ℝ)⁻¹ • (1 + trim (U : Set (d → ℤ)) (center ha)))) F) :
    F 1 = ((SiteTrace.trace ha (entropy α) E + SiteTrace.trace ha (entropy α) (U \ E) -
      SiteTrace.trace ha (entropy α) U : ℝ):ℂ) := by
  have hρ₀ : 0 ≤ ρ := (abs_nonneg _).trans (gap 0)
  obtain ⟨c,hc,hs⟩ := WarmCosine.entropy_expansion α hα ρ hρ₀ hρ
  exact identity_of_series ha E U hEU hρ.le gap c (entropy α) hc hs hF

/-- The finite identity in the notation of the exhausting-lattice
relative trace theorem. -/
theorem entropy_relative_identity (ha : Occupation a) (E U : Finset (d → ℤ)) (hEU : E ⊆ U)
    {α ρ : ℝ} (hα : 0 < α) (hρ : ρ < 1)
    (gap : ∀ t, |2*a t-1| ≤ ρ)
    {F : Operator (d → ℤ) →L[ℂ] ℂ}
    (hF : Represents (WarmSeriesLimit.relative (entropy α) E
      (trim (U : Set (d → ℤ)) (center ha))) F) :
    F 1 = ((SiteTrace.trace ha (entropy α) E + SiteTrace.trace ha (entropy α) (U \ E) -
      SiteTrace.trace ha (entropy α) U : ℝ):ℂ) :=
  entropy_identity ha E U hEU hα hρ gap hF

#print axioms identity_of_series
#print axioms entropy_identity
#print axioms entropy_relative_identity

end Lattice.WarmFiniteSeries
