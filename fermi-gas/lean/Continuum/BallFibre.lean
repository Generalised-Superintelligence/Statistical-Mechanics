module

public import Continuum.SliceLoss

/-!
# Reduction of the ball compression to its chord for a single plane packet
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
namespace Continuum.BallFibre

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

def comparison (y : Plane n) := product b (band y) (reference (Plane n))

theorem stable (y : Plane n) :
    ∀ᵐ s : ℝ, ∀ᶠ w in 𝓝 y, s ∈ (band w).region ↔ s ∈ (band y).region := by
  have m (a : ℝ) : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff]
  filter_upwards [m (-radius y),m (radius y)] with s n k
  have e : |s| ≠ radius y := by
    cases le_total 0 s with
    | inl u => rwa [abs_of_nonneg u]
    | inr u =>
      rw [abs_of_nonpos u]
      exact fun t => n (by linarith only [t])
  have d : Tendsto radius (𝓝 y) (𝓝 (radius y)) := BallChord.continuous.continuousAt
  simp only [band,mem_Ioo,← abs_lt]
  rcases lt_or_gt_of_ne e with u|u
  · exact (d.eventually (lt_mem_nhds u)).mono fun w t => iff_of_true t u
  · exact (d.eventually (gt_mem_nhds u)).mono fun w t => iff_of_false (not_lt_of_ge t.le) u.not_gt

omit [FiniteDimensional ℝ E] in
theorem agree (u : y ∈ (reference (Plane n)).region) :
    ∀ᵐ s : ℝ, ∀ᶠ w in 𝓝 y, (split b).symm (s,w) ∈ (reference E).region ↔
      (split b).symm (s,w) ∈ (comparison b y).region := by
  filter_upwards [stable y] with s p
  filter_upwards [p,isOpen_ball.mem_nhds u] with w t h
  rw [BallChord.inverse b,t]
  simp only [comparison,product,mem_preimage,MeasurableEquiv.apply_symm_apply,mem_prod]
  exact (and_iff_left h).symm

omit [FiniteDimensional ℝ E] in
theorem thin (u : y ∈ (reference (Plane n)).region) :
    Thin b (Band.diff (reference E) (comparison b y)) y ∧
      Thin b (Band.diff (comparison b y) (reference E)) y :=
  ⟨(agree b u).mono fun _ h => h.mono fun _ e k => k.2 (e.mp k.1),
    (agree b u).mono fun _ h => h.mono fun _ e k => k.2 (e.mpr k.1)⟩

theorem replace (A : Window (Plane n)) (f : Dom I) (u : y ∈ (reference (Plane n)).region) :
    Tendsto (fun r : ℝ => ‖kernel (product b I (scale A r)) (reference E) (tensor b f (packet A r y)) -
      kernel (product b I (scale A r)) (comparison b y) (tensor b f (packet A r y))‖) atTop (𝓝 0) := by
  have t := (SliceLoss.negligible b _ A f (thin b u).1).add
    (SliceLoss.negligible b _ A f (thin b u).2)
  rw [zero_add] at t
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => BandEnergy.compare _ _ _ _) t

theorem apply_one (A : Window (Plane n)) (f : Dom I) (u : y ∈ (reference (Plane n)).region) :
    Tendsto (fun r : ℝ => ‖kernel (product b I (scale A r)) (reference E) (tensor b f (packet A r y)) -
      tensor b (kernel I (band y) f) (packet A r y)‖) atTop (𝓝 0) := by
  have t := (replace b A f u).add ((PacketLimit.inside A u).const_mul ‖kernel I (band y) f‖)
  rw [mul_zero,zero_add] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) t
  refine (norm_sub_le_norm_sub_add_norm_sub _ (kernel (product b I (scale A r)) (comparison b y)
    (tensor b f (packet A r y))) _).trans_eq ?_
  rw [comparison,TensorFourier.compression,SectionTensor.sub,SectionTensor.norm]

end Continuum.BallFibre
