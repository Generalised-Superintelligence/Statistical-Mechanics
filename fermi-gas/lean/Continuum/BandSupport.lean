module

public import Continuum.FrequencyCut

/-!
# Closed spectral subspaces and translation invariance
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
namespace Continuum.BandSupport

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

def InBand (U : Set E) (f : Full E) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ U → (𝓕 f : Full E) ξ = 0

theorem zero (U : Set E) : InBand U 0 := by
  unfold InBand
  rw [show 𝓕 (0 : Full E) = 0 from map_zero (fourierCLM ℂ (Full E))]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with p h _
  exact h

theorem sub (h : InBand U f) (k : InBand U g) : InBand U (f-g) := by
  unfold InBand
  rw [fourier_sub]
  filter_upwards [h,k,Lp.coeFn_sub (𝓕 f) (𝓕 g)] with p a b c u
  rw [c,Pi.sub_apply,a u,b u,sub_zero]

theorem add (h : InBand U f) (k : InBand U g) : InBand U (f+g) := by
  unfold InBand
  rw [FourierTransform.fourier_add]
  filter_upwards [h,k,Lp.coeFn_add (𝓕 f) (𝓕 g)] with p a b c u
  rw [c,Pi.add_apply,a u,b u,zero_add]

theorem scale (h : InBand U f) (z : ℂ) : InBand U (z • f) := by
  unfold InBand
  rw [fourier_smul]
  filter_upwards [h,Lp.coeFn_smul z (𝓕 f)] with p a b w
  rw [b,Pi.smul_apply,a w,smul_zero]

theorem translation (h : InBand U f) (a : E) : InBand U (translate a f) := by
  unfold InBand
  rw [FourierMotion.translation]
  filter_upwards [h,WholeSpace.acts a (𝓕 f)] with p b c w
  rw [c,b w,mul_zero]

theorem projection (u : MeasurableSet U) (f : Full E) : InBand U (band U f) := by
  filter_upwards [FrequencyCut.values u f] with p d h
  rw [d,indicator_of_notMem h]

theorem fixed (u : MeasurableSet U) (h : InBand U f) : band U f = f := by
  apply FrequencyCut.inj
  apply Lp.ext
  filter_upwards [h,FrequencyCut.values u f] with p a b
  by_cases l : p ∈ U
  · rw [b,indicator_of_mem l]
  rw [b,indicator_of_notMem l,a l]

theorem closed (u : MeasurableSet U) : IsClosed {f : Full E | InBand U f} := by
  have h : {f : Full E | InBand U f} = {f : Full E | band U f = f} := by
    ext f
    exact ⟨fixed u,fun w => (show band U f = f from w) ▸ projection u f⟩
  rw [h]
  exact isClosed_eq (band U).continuous continuous_id

theorem disjoint (u : MeasurableSet U) (h : InBand V f) (d : Disjoint U V) :
    band U f = 0 := by
  have b : InBand Uᶜ f := by
    filter_upwards [h] with p w v
    exact w (Set.disjoint_left.mp d (not_not.mp v))
  have r := fixed u.compl b
  rw [FrequencyCut.complement u] at r
  exact (sub_eq_self.mp r)

end Continuum.BandSupport
