module

public import Continuum.FrequencyCut
public import Continuum.PlaneCriterion

/-!
# The spatial projection in whole-space Fourier coordinates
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
open Continuum.Band (Window Dom)
open Continuum.PlaneRows (plane fourier projection)
open Continuum.ZeroExtension (pad)
open Continuum.CountKernel (unitMass)
open Continuum.FourierContraction (extend)
namespace Continuum.AngularBand

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D Γ : Window E)

def occupied := angular ⁻¹' Γ.region

omit [FiniteDimensional ℝ E] in
theorem measurable : MeasurableSet (occupied Γ) :=
  Γ.measurable.preimage (show Continuous (angular : E → E) by unfold angular; fun_prop).measurable

theorem jacobian (g : E → ℝ) :
    (∫ ξ in occupied Γ, g (angular ξ)) = unitMass E * ∫ p in Γ.region, g p := by
  have d := volume.integral_comp_smul (Γ.region.indicator g) (-(2*Real.pi))
  rw [smul_eq_mul,abs_inv,abs_pow,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.pi)] at d
  rw [← integral_indicator (measurable Γ),← integral_indicator Γ.measurable,unitMass,← d]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (occupied Γ).indicator _ x = Γ.region.indicator _ (angular x)
    by_cases h : angular x ∈ Γ.region
    · rw [indicator_of_mem (show x ∈ occupied Γ from h),indicator_of_mem h]
    rw [indicator_of_notMem (show x ∉ occupied Γ from h),indicator_of_notMem h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem conjugate (p x : E) : conj (wave x p) = wave (-p) x := by
  rw [wave,wave,map_mul,Complex.conj_ofReal]
  unfold phase
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,
    inner_neg_left,real_inner_comm x,Complex.ofReal_neg,neg_mul,neg_neg,neg_neg]

theorem coefficient (f : Dom D) (p : E) :
    ⟪plane D p,f⟫_ℂ = (↑(Real.sqrt (unitMass E)) : ℂ) * 𝓕 (extend f) (frequency p) := by
  have k : frequency p = (2*Real.pi)⁻¹ • (-p) := by
    rw [frequency,inv_neg,neg_smul,smul_neg]
  rw [k,← FourierContraction.identity D.measurable f (-p),L2.inner_def,FiniteKernel.pair]
  apply integral_congr_ae
  filter_upwards [PlaneRows.amplitude D p] with x h
  rw [h,RCLike.inner_apply',conjugate]

theorem energy (f : Dom D) :
    ‖adjoint (fourier D Γ) f‖^2 = ‖band (occupied Γ) (pad volume D.region f)‖^2 := by
  have r : (∫ p in Γ.region, ‖adjoint (fourier D Γ) f p‖^2) =
      ∫ p in Γ.region, unitMass E * ‖𝓕 (extend f) (frequency p)‖^2 := by
    apply integral_congr_ae
    filter_upwards [PlaneRows.rows D Γ f] with p e
    rw [e,coefficient,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (by unfold unitMass; positivity)]
  rw [← HilbertRows.square,r,integral_const_mul,← jacobian Γ (fun p =>
    ‖𝓕 (extend f) (frequency p)‖^2),FrequencyCut.energy (measurable Γ)]
  apply integral_congr_ae
  have k := FourierMotion.representative (ZeroExtension.extension D.measurable f)
    (FourierContraction.integrable D.measurable (Band.finite D) f)
  filter_upwards [ae_restrict_of_ae k] with x e
  rw [WholeSpace.cancel',e]
  rfl

theorem compression :
    projection D Γ = adjoint (pad volume D.region) ∘L band (occupied Γ) ∘L pad volume D.region := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro f
  let g := pad volume D.region f
  let P := band (occupied Γ)
  change ⟪fourier D Γ (adjoint (fourier D Γ) f),f⟫_ℂ =
    ⟪adjoint (pad volume D.region) (P g),f⟫_ℂ
  have j : ⟪P g,g⟫_ℂ = ⟪P g,P g⟫_ℂ := by
    unfold P
    rw [← adjoint_inner_left (band (occupied Γ)),FrequencyCut.symmetric (measurable Γ),
      FrequencyCut.idempotent (measurable Γ)]
  rw [adjoint_inner_left,← adjoint_inner_right (fourier D Γ)]
  change _ = ⟪P g,g⟫_ℂ
  rw [j,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow,← RCLike.ofReal_pow,energy]

end Continuum.AngularBand
