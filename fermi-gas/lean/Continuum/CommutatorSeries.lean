module

public import Continuum.ProductCost

/-!
# A summable commutator expansion from a series of multipliers
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
open Continuum.RankExpansion (Resolves)
open Continuum.RankBound (Cost)
open Continuum.PhaseDefect (comm)
namespace Continuum.CommutatorSeries

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {ι : Type} {V : ι → H →L[ℂ] H} {c : ι → ℂ} {q : ℝ} {M : ι → ℝ}

omit [CompleteSpace H] in
theorem series (s : HasSum (fun i => c i • V i) A) (K : H →L[ℂ] H) :
    HasSum (fun i => c i • comm (V i) K) (comm A K) := by
  have v := (s.mapL (precomp H K)).sub (s.mapL (postcomp H K))
  refine v.congr_fun fun i => ?_
  change _ = (c i • V i) ∘L K - K ∘L (c i • V i)
  rw [smul_comp,comp_smul,← smul_sub]
  rfl

theorem bound {K : H →L[ℂ] H} (p : 0 < q) (r : q ≤ 1)
    (s : HasSum (fun i => c i • V i) A)
    (h : ∀ i, Cost (comm (V i) K) q (M i))
    (n : Summable fun i => ‖c i‖^q*M i) :
    Cost (comm A K) q (∑' i, ‖c i‖^q*M i) := by
  let e : ULift.{u} ι ≃ ι := Equiv.ulift
  rw [← e.tsum_eq (fun i => ‖c i‖^q*M i)]
  exact RankSum.sum p r (fun i => RankBound.scale (h (e i)) (c (e i)))
    (e.summable_iff.mpr n) (e.hasSum_iff.mpr (series s K))

end Continuum.CommutatorSeries
