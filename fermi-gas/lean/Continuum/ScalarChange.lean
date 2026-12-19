module

public import Continuum.DualChange

/-!
# Moving a dilation between position and momentum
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
open Continuum.VolumeTransport (Valid pull)
open Continuum.FourierRows (wave)
namespace Continuum.ScalarChange

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {e : E ≃ᵐ E} {a : ℝ}

theorem restricted (w : X.region = e '' D.region)
    (p : 0 < a) (h : (volume:Measure E).map e = ENNReal.ofReal ((a^2)⁻¹) • volume) :
    Valid D X e a := by
  have i : e ⁻¹' X.region = D.region := by rw [w,e.injective.preimage_image]
  refine ⟨p,?_⟩
  rw [← Measure.restrict_smul,← h,Measure.restrict_map e.measurable X.measurable,i]

def expand (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (p : r ≠ 0) : E ≃ᵐ E :=
  (Homeomorph.smulOfNeZero r p).toMeasurableEquiv

theorem valid (D : Window E) (p : r ≠ 0) :
    Valid D (scale D r) (expand E p) (Real.sqrt |r^Module.finrank ℝ E|) := by
  have u : 0 < |r^Module.finrank ℝ E| := abs_pos.mpr (pow_ne_zero _ p)
  refine restricted rfl (Real.sqrt_pos.mpr u) ?_
  rw [Real.sq_sqrt u.le,← abs_inv]
  exact Measure.map_addHaar_smul volume p

theorem dilation (p : r ≠ 0) (h : 0 < α) (D Γ : Window E) :
    value α (scale D r) Γ = value α D (scale Γ r) := by
  refine DualChange.transfer (valid D p) (valid Γ p) ?_ h
  intro x y
  change ⟪r • x,y⟫_ℝ = ⟪x,r • y⟫_ℝ
  rw [real_inner_smul_left,real_inner_smul_right]

theorem reflect (D : Window E) :
    Valid D (scale D (-1)) (expand E (show (-1:ℝ) ≠ 0 by norm_num)) 1 := by
  simpa only [abs_pow,abs_neg,abs_one,one_pow,Real.sqrt_one] using
    valid D (show (-1:ℝ) ≠ 0 by norm_num)

end Continuum.ScalarChange
