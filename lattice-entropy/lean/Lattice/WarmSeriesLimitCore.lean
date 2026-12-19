module

public import Lattice.WarmAssemble
public import Lattice.WarmLink
public import Lattice.WarmCutRank

/-! Exhausting finite lattice samples preserves relative trace limits for
quadratically summable Chebyshev expansions. -/

@[expose] public section
noncomputable section
open Filter Topology Polynomial Polynomial.Chebyshev ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace BigOperators Polynomial lp
open Continuum.TraceWeight (Represents)
open Continuum.RankBound (Cost)
open Lattice.SiteMask Lattice.WarmTrace Lattice.WarmCut
namespace Lattice.WarmSeriesLimit

universe u
variable {G : Type u}

/-- These scoped instances make the standard Hilbert-space functional
calculus available at the particular lattice-space abbreviation. -/
scoped instance operatorComplexCFC : ContinuousFunctionalCalculus ℂ (Operator G) IsStarNormal :=
  IsometricContinuousFunctionalCalculus.toContinuousFunctionalCalculus

scoped instance operatorRealCFC : ContinuousFunctionalCalculus ℝ (Operator G) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A:=Operator G)

def relative (f : ℝ → ℝ) (E : Finset G) (X : Operator G) : Operator G :=
  cfc f ((2:ℝ)⁻¹ • (1+splitAt E X)) - cfc f ((2:ℝ)⁻¹ • (1+X))

/-- The same Chebyshev majorant controls the full and every trimmed
relative trace. The polynomial limits can therefore be passed through
the absolutely convergent scalar trace series. -/
theorem trace_limit (E : Finset G) (X : Operator G) (U : ℕ → Finset G)
    (hU : ∀ i, ∀ᶠ n in atTop, i ∈ U n) (hX : IsSelfAdjoint X)
    {ρ : ℝ} (hnorm : ‖X‖ ≤ ρ) (hρ : ρ ≤ 1)
    (c : ℕ → ℝ) (f : ℝ → ℝ)
    (hc : Summable (fun n => |c n| * ((n:ℝ)+1)^2))
    (hs : ∀ x, |x| ≤ ρ → HasSum
      (fun n : ℕ => c n * (T ℝ (n:ℤ)).eval x) (f ((1+x)/2))) :
    ∃ W : Weight (Space G), ∃ Wn : ℕ → Weight (Space G),
      Represents (relative f E X) W ∧
      (∀ n, Represents (relative f E (trim (U n : Set G) X)) (Wn n)) ∧
      Tendsto (fun n => Wn n 1) atTop (𝓝 (W 1)) := by
  let M : ℝ := 2 * E.card
  have hD : Cost (splitAt E X-X) 1 M := split_cost E X (hnorm.trans hρ)
  obtain ⟨W,wrep,g,gsum,gData⟩ := WarmAssemble.trace_series
    (split_selfAdjoint E hX) hX hρ (split_bound E X hnorm) hnorm hD c f hc hs
  have hDn (n : ℕ) : Cost (splitAt E (trim (U n : Set G) X)-trim (U n : Set G) X) 1 M :=
    split_cost E _ ((trim_bound _ X hnorm).trans hρ)
  choose Wn wnRep gn gnSum gnData using fun n =>
    WarmAssemble.trace_series
      (split_selfAdjoint E (trim_selfAdjoint (U n : Set G) hX))
      (trim_selfAdjoint (U n : Set G) hX) hρ
      (split_bound E _ (trim_bound _ X hnorm)) (trim_bound _ X hnorm) (hDn n) c f hc hs
  refine ⟨W,Wn,wrep,wnRep,?_⟩
  have lim (k : ℕ) : Tendsto (fun n => gn n k) atTop (𝓝 (g k)) := by
    obtain ⟨V,vRep,eqg⟩ := (gData k).2
    choose Vn vnRep eqgn using fun n => (gnData n k).2
    have h := WarmLink.polynomial_tendsto E X U hU (hnorm.trans hρ) hD
      (T ℝ (k:ℤ)) vRep vnRep
    simpa only [eqg,eqgn] using h.const_mul (c k:ℂ)
  have bound : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ‖gn n k‖ ≤ |c k| * ((k:ℝ)+1)^2*M :=
    Eventually.of_forall fun n k => (gnData n k).1
  have limsum := tendsto_tsum_of_dominated_convergence (hc.mul_right M) lim bound
  have eq : (fun n => ∑' k, gn n k) = fun n => Wn n 1 :=
    funext fun n => (gnSum n).tsum_eq
  rw [eq,gsum.tsum_eq] at limsum
  exact limsum

#print axioms trace_limit

end Lattice.WarmSeriesLimit
