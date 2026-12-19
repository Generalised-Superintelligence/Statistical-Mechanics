module

public import Continuum.PlanePacket

/-!
# Concentration of the packet energy at the selected transverse momentum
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
namespace Continuum.PacketLimit

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

theorem sample (A : Window (Plane n)) (y : Plane n) {F : Plane n → ℝ} {K c : ℝ}
    (m : Measurable F) (h : ∀ z, ‖F z‖ ≤ K) (t : Tendsto F (𝓝 y) (𝓝 c)) :
    Tendsto (fun r : ℝ => ∫ w, F w * ‖value (packet A r y) w‖^2)
      atTop (𝓝 (c * ‖row A 0‖^2)) := by
  let d := fun z => ‖value (row A 0) z‖^2
  have a : Measurable d := (PlaneRow.measurable A _).norm.pow_const _
  have j : Integrable d := PlaneRow.integrable A _
  have k : Tendsto (fun r : ℝ => ∫ z, F (y + r⁻¹ • z) * d z) atTop
      (𝓝 (∫ z, c * d z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => K*d z)
      (Eventually.of_forall fun r => ((m.comp
        (show Continuous (fun z => y + r⁻¹ • z) by fun_prop).measurable).mul a).aestronglyMeasurable)
      (Eventually.of_forall fun r => ae_of_all _ fun z => ?_) (j.const_mul _) ?_
    · rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ d z from sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)
    exact ae_of_all _ fun z => (t.comp (show Tendsto (fun r : ℝ => y + r⁻¹ • z)
      atTop (𝓝 y) by
        simpa using (tendsto_const_nhds (x:=y)).add
          ((tendsto_inv_atTop_zero (𝕜:=ℝ)).smul_const z))).mul_const _
  rw [integral_const_mul,show (∫ z, d z) = _ from PlaneRow.energy A (row A 0)] at k
  exact k.congr' ((eventually_gt_atTop (0:ℝ)).mono fun r p => (PlanePacket.integrate A p y F).symm)

theorem of_square {a b : ℝ → ℝ} (h : ∀ r, 0 ≤ a r) (j : ∀ᶠ r in atTop, a r ^ 2 ≤ b r)
    (t : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have u := squeeze_zero' (Eventually.of_forall fun r => sq_nonneg (a r)) j t
  simpa [Real.sqrt_sq (h _)] using u.sqrt

theorem inside (A : Window (Plane n)) (u : y ∈ (reference (Plane n)).region) :
    Tendsto (fun r : ℝ =>
      ‖kernel (scale A r) (reference (Plane n)) (packet A r y) - packet A r y‖) atTop (𝓝 0) := by
  let S := (reference (Plane n)).region
  have v : Tendsto (S.indicator (fun _ => (1:ℝ))) (𝓝 y) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [isOpen_ball.mem_nhds u] with z e
    exact (indicator_of_mem (show z ∈ S from e) (fun _ => (1:ℝ))).symm
  have t := sample A y ((measurable_const (a:=(1:ℝ))).indicator (reference (Plane n)).measurable)
    (K:=1) (fun z => by simp [indicator]; split <;> simp) v
  have u' (r : ℝ) : (∫ w, (reference (Plane n)).region.indicator (fun _ => (1:ℝ)) w *
      ‖value (packet A r y) w‖^2) =
      ∫ w in (reference (Plane n)).region, ‖value (packet A r y) w‖^2 := by
    rw [← integral_indicator (reference (Plane n)).measurable]
    exact integral_congr_ae (ae_of_all _ fun w => by simp [indicator])
  simp only [u',one_mul] at t
  have a := (tendsto_const_nhds (x:=‖row A 0‖^2)).sub t
  rw [sub_self] at a
  refine of_square (fun _ => norm_nonneg _) ?_ a
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
  simpa only [PlanePacket.norm A p] using
    BandEnergy.missing (scale A r) (reference (Plane n)) (packet A r y)

end Continuum.PacketLimit
