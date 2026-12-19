module

public import Continuum.EntropyThreshold

/-!
# Subvolume growth for all positive Rényi orders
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
namespace Continuum.EntropyDensity

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable (D Γ : Window E)

theorem limit (p : 0 < α) :
    Tendsto (fun r : ℝ => Band.trace D (scale Γ r) (entropy α) / r^Module.finrank ℝ E)
      atTop (𝓝 0) := by
  obtain ⟨s,h,g⟩ := EntropyThreshold.bound (E := E) p
  obtain ⟨M,m,b⟩ := PowerEnvelope.uniform D Γ h
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  let t := ε/2/(M+1)
  have k : 0 < t := by unfold t; positivity
  obtain ⟨K,v,w⟩ := g t k
  have j := (VarianceDensity.limit D Γ).const_mul K
  rw [mul_zero] at j
  filter_upwards [eventually_ge_atTop (1:ℝ),j.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/2 by positivity))] with r i l
  obtain ⟨a,c⟩ := w D (scale Γ r)
  have ir : 0 < r := zero_lt_one.trans_le i
  let d := r^Module.finrank ℝ E
  have y : 0 < d := by unfold d; positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg a y.le)]
  have x := b (X := D) (subset_refl _) i
  rw [PowerEnvelope.exchange _ _ h.1] at x
  have u : t * M < ε/2 := calc
    _ < t * (M+1) := by linarith
    _ = _ := div_mul_cancel₀ _ (by positivity)
  calc
    _ ≤ (t * (M*d) + K * Band.trace D (scale Γ r) variance) / d :=
      div_le_div_of_nonneg_right
        (c.trans (add_le_add_left (mul_le_mul_of_nonneg_left x k.le) _)) y.le
    _ = t*M + K * (Band.trace D (scale Γ r) variance / d) := by
      rw [add_div,← mul_assoc,mul_div_cancel_right₀ _ y.ne',mul_div_assoc]
    _ < ε := by
      change K * (Band.trace D (scale Γ r) variance / d) < ε/2 at l
      linarith

theorem remainder (p : 0 < α) :
    Tendsto (fun r : ℝ => value α D (scale Γ r) / r^Module.finrank ℝ E) atTop (𝓝 0) := by
  have w := (limit D Γ p).sub ((VarianceDensity.limit D Γ).mul_const (weight α))
  rw [zero_mul,sub_zero] at w
  refine w.congr' (Eventually.of_forall fun r => ?_)
  dsimp only [value,excess]
  ring

theorem spatial (p : 0 < α) :
    Tendsto (fun r : ℝ => value α (scale D r) Γ / r^Module.finrank ℝ E) atTop (𝓝 0) := by
  apply (remainder D Γ p).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
  rw [ScalarChange.dilation h.ne' p]

end Continuum.EntropyDensity
