module

public import Continuum.ZeroExtension
public import Continuum.Band

/-!
# Compressing every spatial window in the same Hilbert space
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.FourierTrace Continuum.FourierRows Continuum.FermiSpectrum
open Continuum.GramSeries (quad)
open Continuum.PhaseModulation
open Continuum.PositiveTrace (Spectrum)
open Continuum.RenyiTrace
open Continuum.CutTrace (Represents)
open Continuum.RankBound (Cost)
open Continuum.PhaseDefect (comm)
open Continuum.MixedReduction (Functional)
open Continuum.OrthogonalJoin (embed)
open scoped Pointwise
open Continuum.Band (Window Dom kernel move diff data)
open Continuum.Mixer (UnitaryMap)
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (pad mark)
namespace Continuum.SpatialMask

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (D X Γ : Window E)

def mask : Dom D →L[ℂ] Dom D :=
  pad (volume.restrict D.region) X.region ∘L adjoint (pad (volume.restrict D.region) X.region)

theorem acts : Acts (mask D X) (mark X.region) :=
  ZeroExtension.mask _ X.measurable

theorem bound : ‖mask D X‖ ≤ 1 := by
  refine Multipliers.bound (acts D X) zero_le_one (ae_of_all _ fun x => ?_)
  by_cases h : x ∈ X.region <;> simp [mark,h]

def includeMap : Dom X →L[ℂ] Dom D :=
  adjoint (pad volume D.region) ∘L pad volume X.region

theorem image (f : Dom X) : includeMap D X f =ᵐ[volume.restrict D.region]
    X.region.indicator (f : E → ℂ) := by
  rw [includeMap,comp_apply,pad,adjoint_adjoint]
  exact (ZeroExtension.action _ _).trans (ae_restrict_of_ae (ZeroExtension.extension X.measurable f))

theorem back (i : X.region ⊆ D.region) (f : Dom D) :
    adjoint (includeMap D X) f =ᵐ[volume.restrict X.region] f := by
  rw [includeMap,adjoint_comp,adjoint_adjoint,comp_apply,
    show adjoint (pad volume X.region) = ZeroExtension.restrict volume X.region from adjoint_adjoint _]
  refine (ZeroExtension.action _ _).trans ?_
  filter_upwards [ae_restrict_of_ae (ZeroExtension.extension D.measurable f),
    ae_restrict_mem X.measurable] with x v h
  rw [v,indicator_of_mem (i h)]

theorem inner (i : X.region ⊆ D.region) (f g : Dom X) :
    ⟪includeMap D X f,includeMap D X g⟫_ℂ = ⟪f,g⟫_ℂ := by
  have e : adjoint (includeMap D X) (includeMap D X g) = g := by
    apply Lp.ext
    refine (back D X i _).trans ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset i (image D X g),
      ae_restrict_mem X.measurable] with x v h
    rw [v,indicator_of_mem h]
  rw [← adjoint_inner_right (includeMap D X),e]

theorem projection (i : X.region ⊆ D.region) :
    includeMap D X ∘L adjoint (includeMap D X) = mask D X := by
  apply Multipliers.unique _ (acts D X)
  intro f
  rw [comp_apply]
  refine (image D X _).trans ?_
  have k := (ae_eq_restrict_iff_indicator_ae_eq X.measurable).mp (back D X i f)
  filter_upwards [ae_restrict_of_ae k] with p v
  rw [v]
  by_cases h : p ∈ X.region <;> simp [mark,h]

theorem transform (i : X.region ⊆ D.region) (f : Dom X) (p : E) :
    value (includeMap D X f) p = value f p := by
  have v := image D X f
  have e (g : E → ℂ) :
      (∫ x in D.region, X.region.indicator g x) = ∫ x in X.region, g x := by
    rw [integral_indicator X.measurable,Measure.restrict_restrict_of_subset i]
  rw [value,value,← e]
  apply integral_congr_ae
  filter_upwards [v] with x h
  rw [h,indicator_mul_right]

theorem compression (i : X.region ⊆ D.region) :
    adjoint (includeMap D X) ∘L kernel D Γ ∘L includeMap D X = kernel X Γ := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro f
  change ⟪adjoint (includeMap D X) (kernel D Γ (includeMap D X f)),f⟫_ℂ = ⟪kernel X Γ f,f⟫_ℂ
  rw [adjoint_inner_left,Band.diagonal,Band.diagonal]
  simp_rw [transform D X i]

theorem compression_trace {G H : Type u}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] G) (A : H →L[ℂ] H) (P K : G →L[ℂ] G) (F : Functional)
    (n : ∀ x y, ⟪T x,T y⟫_ℂ = ⟪x,y⟫_ℂ)
    (r : Represents A F) (w : adjoint T ∘L K ∘L T = A) (e : T ∘L adjoint T = P) :
    Represents (embed P K) F := by
  have k : embed T A = embed P K := by
    rw [← w,← e]
    simp only [embed,adjoint_comp,adjoint_adjoint,comp_assoc]
  rw [← k]
  exact CutTrace.isometry T n r

theorem represents (i : X.region ⊆ D.region) :
    Represents (embed (mask D X) (kernel D Γ)) (Band.trace X Γ) :=
  compression_trace (includeMap D X) (kernel X Γ) (mask D X) (kernel D Γ) (Band.trace X Γ)
    (inner D X i) (Band.represents X Γ) (compression D X Γ i) (projection D X i)

end Continuum.SpatialMask
