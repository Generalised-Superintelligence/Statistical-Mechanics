module

public import Continuum.ReflectionTrace
public import Continuum.NumberVariance

/-!
# Vanishing variance density for arbitrary bounded measurable windows
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (test price)
open Continuum.RankBound (Cost)
open Continuum.CutTrace (Represents)
open Continuum.MixedReduction (Functional)
open Continuum.VarianceResolvent (variance)
open Continuum.EntropyBudget (Controlled)
open Continuum.Band (Window Dom kernel)
open Continuum.OrthogonalJoin (embed)
open scoped NNReal Pointwise ENNReal
open Continuum.Band (data)
open Continuum.UnitShell (tile)
open Continuum.ScaledMixed (scale)
open Continuum.CountKernel (unitMass)
open Continuum.TraceExcess (value excess weight)
open Continuum.PowerEnvelope (moment)
open Continuum.Band (finite)
open Continuum.Cosine (deficit)
open Continuum.SpectralBody (angular)
open Continuum.DampedPair (pair)
open Continuum.Renyi (entropy)
namespace Continuum.VarianceDensity

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

omit [FiniteDimensional ℝ E] in
theorem continuous (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Continuous (pair μ ν) := by
  apply continuous_of_dominated (bound := fun _ => 2 * ν.real univ)
  · intro r
    exact ((Cosine.limit ν).comp (continuous_const.smul continuous_id)).aestronglyMeasurable
  · intro r
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Cosine.cap ν _
  · exact integrable_const _
  exact ae_of_all _ fun x => (Cosine.limit ν).comp (continuous_id.smul continuous_const)

theorem count (D Γ : Window E) :
    Band.trace D Γ variance = CountKernel.variance D.region Γ.region :=
  (FermiSpectrum.count (data D Γ) D.measurable Γ.measurable).tsum_eq

theorem identity (D Γ : Window E) (p : 0 < r) :
    Band.trace D (scale Γ r) variance / r^Module.finrank ℝ E =
      unitMass E * pair (angular D.region) (angular Γ.region) r⁻¹ := by
  rw [SignedDuality.exchange _ _ CutTrace.fluctuation,count]
  change CountKernel.variance (r • Γ.region) D.region / _ = _
  rw [NumberVariance.identity Γ.measurable (finite Γ) D.measurable (finite D) p]
  field_simp

theorem limit (D Γ : Window E) :
    Tendsto (fun r : ℝ => Band.trace D (scale Γ r) variance / r^Module.finrank ℝ E)
      atTop (𝓝 0) := by
  let _ := SpectralBody.spectral D.measurable (finite D)
  let _ := SpectralBody.spectral Γ.measurable (finite Γ)
  have t := ((continuous (angular D.region) (angular Γ.region)).continuousAt.tendsto.comp
    tendsto_inv_atTop_zero).const_mul (unitMass E)
  have u : pair (angular D.region) (angular Γ.region) 0 = 0 := by
    simp [pair,Cosine.zero]
  rw [u,mul_zero] at t
  exact t.congr' ((eventually_gt_atTop (0:ℝ)).mono (fun _ h => (identity D Γ h).symm))

end Continuum.VarianceDensity
