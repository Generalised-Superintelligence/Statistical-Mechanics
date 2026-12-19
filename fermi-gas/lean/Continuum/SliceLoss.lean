module

public import Continuum.PacketLimit

/-!
# Tangential disintegration and a criterion for negligible bands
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
namespace Continuum.SliceLoss

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

def piece (Γ : Window E) (f : Dom I) (w : Plane n) (s : ℝ) :=
  if (split b).symm (s,w) ∈ Γ.region then ‖value f s‖^2 else 0

def energy (Γ : Window E) (f : Dom I) (w : Plane n) := ∫ s, piece b Γ f w s

omit [FiniteDimensional ℝ E] in
theorem measurable (Γ : Window E) (f : Dom I) :
    Measurable (Function.uncurry (piece b Γ f)) := by
  let m : MeasurableSet {z : Plane n × ℝ | (split b).symm (z.2,z.1) ∈ Γ.region} :=
    Γ.measurable.preimage ((split b).symm.measurable.comp (measurable_snd.prodMk measurable_fst))
  exact (((PlaneRow.measurable I f).comp measurable_snd).norm.pow_const 2).indicator m

omit [FiniteDimensional ℝ E] in
theorem majorant (Γ : Window E) (f : Dom I) (w : Plane n) (s : ℝ) :
    ‖piece b Γ f w s‖ ≤ ‖value f s‖^2 := by
  unfold piece
  split
  · exact (Real.norm_of_nonneg (sq_nonneg _)).le
  · rw [norm_zero]
    exact sq_nonneg _

omit [FiniteDimensional ℝ E] in
theorem bound (Γ : Window E) (f : Dom I) (w : Plane n) :
    ‖energy b Γ f w‖ ≤ ‖f‖^2 :=
  (norm_integral_le_of_norm_le (PlaneRow.integrable I f)
    (ae_of_all _ (majorant b Γ f w))).trans_eq (PlaneRow.energy I f)

theorem formula (Γ : Window E) (f : Dom I) (g : Dom A) :
    (∫ p in Γ.region, ‖value (tensor b f g) p‖^2) =
      ∫ w, energy b Γ f w * ‖value g w‖^2 := by
  let F := Γ.region.indicator (fun p => ‖value (tensor b f g) p‖^2)
  have j := (preserves b).symm
  have e := (j.integrable_comp_emb (split b).symm.measurableEmbedding).mpr
    ((PlaneRow.integrable (product b I A) (tensor b f g)).indicator Γ.measurable)
  change Integrable (fun z : ℝ × Plane n => F ((split b).symm z)) (volume.prod volume) at e
  rw [← integral_indicator Γ.measurable,← j.integral_comp' F]
  refine (integral_prod_symm _ e).trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    change (∫ s : ℝ, F ((split b).symm (s,w))) = energy b Γ f w * ‖value g w‖^2
    rw [energy,← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      change F ((split b).symm (s,w)) = piece b Γ f w s * ‖value g w‖^2
      simp only [F,indicator,piece,TensorFourier.pairing,MeasurableEquiv.apply_symm_apply,
        norm_mul,mul_pow]
      split <;> simp

def Thin (Γ : Window E) (y : Plane n) :=
  ∀ᵐ s : ℝ, ∀ᶠ w in 𝓝 y, (split b).symm (s,w) ∉ Γ.region

omit [FiniteDimensional ℝ E] in
theorem vanish (Γ : Window E) (f : Dom I) (u : Thin b Γ y) :
    Tendsto (energy b Γ f) (𝓝 y) (𝓝 0) := by
  have e := tendsto_integral_filter_of_dominated_convergence (l:=𝓝 y) (F:=piece b Γ f)
    (f:=fun _ => (0:ℝ)) (fun s => ‖value f s‖^2)
    (Eventually.of_forall fun w => ((measurable b Γ f).comp
      (measurable_const (a:=w) |>.prodMk measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun w => ae_of_all _ (majorant b Γ f w))
    (PlaneRow.integrable I f) (u.mono fun s h => tendsto_const_nhds.congr'
      (h.mono fun w t => (ite_eq_right t).symm))
  rw [integral_zero] at e
  exact e

theorem negligible (Γ : Window E) (A : Window (Plane n)) (f : Dom I) (u : Thin b Γ y) :
    Tendsto (fun r : ℝ =>
      ‖kernel (product b I (scale A r)) Γ (tensor b f (packet A r y))‖) atTop (𝓝 0) := by
  have t := PacketLimit.sample A y (measurable b Γ f).stronglyMeasurable.integral_prod_right'.measurable
    (bound b Γ f) (vanish b Γ f u)
  rw [zero_mul] at t
  refine PacketLimit.of_square (fun _ => norm_nonneg _) (Eventually.of_forall fun r => ?_) t
  exact (BandEnergy.cost _ Γ _).trans_eq (formula b Γ f (packet A r y))

end Continuum.SliceLoss
