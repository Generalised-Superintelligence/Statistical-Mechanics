module

public import Continuum.ExponentialLimit
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Splitting real data into complementary Fourier half-spaces
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
open Continuum.BoundedMultiplier (op Bound)
open Continuum.SpatialCut (cut)
open Continuum.FrequencyCut (band moved)
open Continuum.BandSupport (InBand)
open scoped ENNReal
open Continuum.BallMean (smooth mass)
namespace Continuum.HardySplit

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

variable {ν : E} {s : ℝ}

def lower (ν : E) (s : ℝ) := {x : E | ⟪ν,x⟫_ℝ ≤ s}

omit [FiniteDimensional ℝ E] in
theorem measurable (ν : E) (s : ℝ) : MeasurableSet (lower ν s) :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const |>.measurableSet

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem left (ν : E) (s : ℝ) :
    ∀ x ∈ lower ν 0, ∀ y ∈ lower ν s, x+y ∈ lower ν s := by
  intro x h y k
  change ⟪ν,x+y⟫_ℝ ≤ s
  rw [inner_add_right]
  exact add_le_of_nonpos_of_le h k

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem right (ν : E) (s : ℝ) :
    ∀ x ∈ (lower ν 0)ᶜ, ∀ y ∈ (lower ν s)ᶜ, x+y ∈ (lower ν s)ᶜ := by
  intro x h y k
  change ¬⟪ν,x+y⟫_ℝ ≤ s
  rw [inner_add_right]
  exact not_le.mpr (lt_add_of_pos_of_lt (lt_of_not_ge h) (lt_of_not_ge k))

theorem null (h : ν ≠ 0) : ∀ᵐ x ∂volume, ⟪ν,x⟫_ℝ ≠ 0 := by
  let L := (innerSL ℝ ν).toLinearMap
  have d : LinearMap.ker L ≠ ⊤ := by
    intro e
    have t : ν ∈ LinearMap.ker L := by rw [e]; exact Submodule.mem_top
    exact (real_inner_self_pos.mpr h).ne' t
  rw [ae_iff]
  simpa only [not_ne_iff] using
    (show volume {x | ⟪ν,x⟫_ℝ = 0} = 0 from Measure.addHaar_submodule volume _ d)

theorem reflected (h : ν ≠ 0) (f : Full E) :
    star (band (lower ν 0) f) = band (lower ν 0)ᶜ (star f) := by
  apply FrequencyCut.inj
  apply Lp.ext
  have m := measurable ν 0
  filter_upwards [FourierReflection.values (band (lower ν 0) f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (FrequencyCut.values m f),
    FrequencyCut.values m.compl (star f),FourierReflection.values f,null h] with x a b c d w
  have l : -x ∈ lower ν 0 ↔ x ∈ (lower ν 0)ᶜ := by
    simp only [lower,mem_ofPred,mem_compl_iff,inner_neg_right,neg_nonpos,not_le]
    exact ⟨fun h => lt_of_le_of_ne h w.symm,le_of_lt⟩
  rw [a,b,c]
  by_cases q : x ∈ (lower ν 0)ᶜ
  · rw [indicator_of_mem q,indicator_of_mem (l.mpr q),d]
  rw [indicator_of_notMem q,indicator_of_notMem (mt l.mp q),map_zero]

theorem split (h : ν ≠ 0) (k : star f = f) :
    band (lower ν 0) f + star (band (lower ν 0) f) = f := by
  rw [reflected h,k,FrequencyCut.complement (measurable ν 0),add_sub_cancel]

end Continuum.HardySplit
