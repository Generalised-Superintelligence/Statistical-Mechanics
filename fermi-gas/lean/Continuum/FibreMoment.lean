module

public import Continuum.PacketPowers

/-!
# Convergence in the momentum integral and disintegration of each trace moment
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise BigOperators ComplexConjugate
open Continuum.GraphWindow (Smooth)
open Continuum.Band (Window Dom finite)
open Continuum.ScaledMixed (scale)
open Continuum.Directions (Sphere)
open Continuum.Rectangles (box)
open Continuum.WidthOperator (Valid)
open Continuum.SlabLimit (Law sectionBox)
open Continuum.CountKernel (unitMass)
open Continuum.FourierRows (wave phase)
open Continuum.SectionCoordinates (Plane split preserves)
open Continuum.Cylinder (product interval base)
open Continuum.RoundWindow (reference)
open Continuum.Dilation (leave loss)
open Continuum.ProjectedArea (half)
open Continuum.BallChord (band radius)
open Continuum.IntervalExcess (line)
open Continuum.UniversalExcess (scalar)
open Continuum.Band (kernel)
open Continuum.FourierTrace (transform)
open Continuum.Cylinder (preserves_product)
open Continuum.SectionTensor (tensor)
open ContinuousLinearMap (adjoint)
open Continuum.PhaseModulation (value)
open Continuum.PlaneRow (row)
open Continuum.PlanePacket (packet)
open Continuum.SliceLoss (Thin)
open Continuum.RowMoment (diagonal)
namespace Continuum.FibreMoment

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

variable (I : Window ℝ) (A : Window (Plane n)) (m : ℕ)

def mass (A : Window (Plane n)) := unitMass (Plane n) * volume.real A.region

def sample (r : ℝ) (x : E) :=
  diagonal (product b I (scale A r)) (reference E) m x / r^n

def density (x : E) :=
  diagonal I (band (split b x).2) m (split b x).1 * mass A

theorem measured (r : ℝ) :
    AEStronglyMeasurable (sample b I A m r) (volume.restrict (reference E).region) :=
  ((RowMoment.integrable (product b I (scale A r)) (reference E) m).div_const (r^n)).aestronglyMeasurable

theorem bound (p : 0 < r) (x : E) :
    ‖sample b I A m r x‖ ≤ unitMass E * volume.real I.region * volume.real A.region := by
  rw [sample,norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ r^n)]
  refine (div_le_div_of_nonneg_right (RowMoment.bound _ _ _ _) (by positivity)).trans_eq ?_
  rw [Cylinder.mass,PowerEnvelope.scaled_volume _ p,show Module.finrank ℝ (Plane n) = n by simp [Plane]]
  field_simp

theorem pointwise : ∀ᵐ x ∂volume.restrict (reference E).region,
    Tendsto (fun r => sample b I A m r x) atTop (𝓝 (density b I A m x)) := by
  filter_upwards [ae_restrict_mem (reference E).measurable] with x h
  have u := BallChord.base_mem ((BallChord.criterion b x).mp h)
  have t := PacketPowers.limit b A u I m (split b x).1
  rw [Prod.mk.eta,MeasurableEquiv.symm_apply_apply] at t
  exact t

theorem integrable : IntegrableOn (density b I A m) (reference E).region := by
  refine IntegrableOn.of_bound (finite (reference E))
    (aestronglyMeasurable_of_tendsto_ae atTop (measured b I A m) (pointwise b I A m))
    (unitMass E * volume.real I.region * volume.real A.region) ?_
  filter_upwards [pointwise b I A m] with x t
  exact le_of_tendsto t.norm ((eventually_gt_atTop (0:ℝ)).mono fun r p => bound b I A m p x)

omit [FiniteDimensional ℝ E] in
theorem fibre (y : Plane n) :
    (∫ s in (band y).region, density b I A m ((split b).symm (s,y))) =
      Band.trace I (band y) (fun x => x^(m+1)) * mass A := by
  simp only [density,MeasurableEquiv.apply_symm_apply,integral_mul_const,RowMoment.formula]

include b in
theorem slices :
    IntegrableOn (fun y => Band.trace I (band y) (fun x => x^(m+1)) * mass A)
      (reference (Plane n)).region := by
  let g := (reference E).region.indicator (density b I A m)
  have j := (preserves b).symm
  have e := (j.integrable_comp_emb (split b).symm.measurableEmbedding).mpr
    ((integrable b I A m).integrable_indicator (reference E).measurable)
  change Integrable (fun z : ℝ × Plane n => g ((split b).symm z)) (volume.prod volume) at e
  refine e.integral_prod_right.integrableOn.congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← fibre b I A m y,← integral_indicator (band y).measurable]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by simp only [g,indicator,BallChord.inverse b]

theorem limit :
    Tendsto (fun r : ℝ => Band.trace (product b I (scale A r)) (reference E)
      (fun x => x^(m+1)) / r^n) atTop
      (𝓝 (∫ y in (reference (Plane n)).region,
        Band.trace I (band y) (fun x => x^(m+1)) * mass A)) := by
  have t := tendsto_integral_filter_of_dominated_convergence
    (fun _ => unitMass E * volume.real I.region * volume.real A.region)
    (Eventually.of_forall (measured b I A m))
    ((eventually_gt_atTop (0:ℝ)).mono fun r p => ae_of_all _ (bound b I A m p))
    (integrableOn_const (finite (reference E)).ne) (pointwise b I A m)
  rw [BallChord.disintegrate b (integrable b I A m)] at t
  simp only [sample,integral_div,fibre] at t
  simpa only [RowMoment.formula] using t

end Continuum.FibreMoment
