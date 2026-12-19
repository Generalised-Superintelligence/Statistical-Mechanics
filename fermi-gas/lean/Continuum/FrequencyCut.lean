module

public import Continuum.SpatialCut

/-!
# Whole-space projections with a sharp Fourier cutoff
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
namespace Continuum.FrequencyCut

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

def band (U : Set E) : Full E →L[ℂ] Full E :=
  fourierInvCLM ℂ (Full E) ∘L cut U ∘L fourierCLM ℂ (Full E)

theorem transform (U : Set E) (f : Full E) :
    𝓕 (band U f) = cut U (𝓕 f) := fourier_fourierInv_eq _

theorem values (u : MeasurableSet U) (f : Full E) :
    ⇑(𝓕 (band U f) : Full E) =ᵐ[volume] U.indicator ⇑(𝓕 f : Full E) := by
  rw [transform]
  exact SpatialCut.apply u _

theorem inj {f g : Full E} (h : 𝓕 f = 𝓕 g) : f = g := (Lp.fourierTransformₗᵢ E ℂ).injective h

theorem norm (u : MeasurableSet U) (f : Full E) : ‖band U f‖ ≤ ‖f‖ := by
  rw [← Lp.norm_fourier_eq (band U f),transform,← Lp.norm_fourier_eq f]
  exact SpatialCut.norm u _

theorem idempotent (u : MeasurableSet U) (f : Full E) : band U (band U f) = band U f := by
  apply inj
  rw [transform,transform,SpatialCut.idempotent u]

theorem symmetric (u : MeasurableSet U) : adjoint (band U) = band U := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [adjoint_inner_right,← Lp.inner_fourier_eq,← Lp.inner_fourier_eq g (band U f),
    transform,transform,← adjoint_inner_left,SpatialCut.symmetric u]

theorem complement (u : MeasurableSet U) (f : Full E) :
    band Uᶜ f = f - band U f := by
  apply inj
  rw [transform,fourier_sub,transform,SpatialCut.complement u]

theorem energy (u : MeasurableSet U) (f : Full E) :
    ‖band U f‖^2 = ∫ ξ in U, ‖(𝓕 f : Full E) ξ‖^2 := by
  rw [← Lp.norm_fourier_eq (band U f),transform,SpatialCut.energy u]

theorem split (u : MeasurableSet U) (f : Full E) :
    ‖band U f‖^2 + ‖band Uᶜ f‖^2 = ‖f‖^2 := by
  rw [← Lp.norm_fourier_eq (band U f),← Lp.norm_fourier_eq (band Uᶜ f),transform,transform,
    SpatialCut.split u,Lp.norm_fourier_eq]

theorem commutes (u : MeasurableSet U) (a : E) (f : Full E) :
    translate a (band U f) = band U (translate a f) := by
  apply inj
  rw [FourierMotion.translation,transform,transform,FourierMotion.translation]
  exact DFunLike.congr_fun (BoundedMultiplier.commute (WholeSpace.acts a)
    (SpatialCut.acts u)) (𝓕 f)

def moved (U : Set E) (a : E) := {p | p+a ∈ U}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable (u : MeasurableSet U) (a : E) : MeasurableSet (moved U a) :=
  u.preimage (measurable_id.add_const a)

theorem conjugate (u : MeasurableSet U) (a : E) (f : Full E) :
    band U (modulate a f) = modulate a (band (moved U a) f) := by
  apply inj
  apply Lp.ext
  filter_upwards [values u (modulate a f),FourierReflection.shift_values f a,
    FourierReflection.shift_values (band (moved U a) f) a,
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae
      (values (measurable u a) f)] with p r d t i
  rw [r,t,i]
  by_cases k : p ∈ U <;> simp [moved,k,d]

end Continuum.FrequencyCut
