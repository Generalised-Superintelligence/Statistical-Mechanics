module

public import Continuum.RowMoment

/-!
# Propagation of transverse packets through all powers of the ball compression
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
namespace Continuum.PacketPowers

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

variable (A : Window (Plane n))

theorem propagate (u : y ∈ (reference (Plane n)).region) (m : ℕ) (f : Dom I) :
    Tendsto (fun r : ℝ =>
      ‖(kernel (product b I (scale A r)) (reference E) ^ m) (tensor b f (packet A r y)) -
        tensor b ((kernel I (band y) ^ m) f) (packet A r y)‖) atTop (𝓝 0) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    change Tendsto (fun r => ‖tensor b f (packet A r y) - tensor b f (packet A r y)‖) _ _
    simp
  | succ m h =>
    have k := h.add (BallFibre.apply_one b A ((kernel I (band y) ^ m) f) u)
    rw [zero_add] at k
    refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) k
    rw [pow_succ',pow_succ']
    let P := kernel (product b I (scale A r)) (reference E)
    let g := (kernel I (band y) ^ m) f
    let v := packet A r y
    change ‖P ((P ^ m) (tensor b f v)) - tensor b (kernel I (band y) g) v‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P (tensor b g v)) _).trans (add_le_add ?_ le_rfl)
    rw [← map_sub]
    exact BandEnergy.contract _ _ _

theorem lift (p : 0 < r) (s : ℝ) (y : Plane n) :
    row (product b I (scale A r)) ((split b).symm (s,y)) =
      (↑(Real.sqrt (r^n)):ℂ) • tensor b (row I s) (packet A r y) := by
  rw [PlaneRow.factor b,MeasurableEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [SectionTensor.acts b (row I s) (row (scale A r) y),
    Lp.coeFn_smul (↑(Real.sqrt (r^n)):ℂ) (tensor b (row I s) (packet A r y)),
    SectionTensor.acts b (row I s) (packet A r y),
    SectionTensor.last b _ (Lp.coeFn_smul (↑(Real.sqrt (r^n)):ℂ)⁻¹ (row (scale A r) y)) I]
    with x t a c e
  rw [t,a,Pi.smul_apply,c,packet,e,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have z : (↑(Real.sqrt (r^n)):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos p n)).ne'
  field_simp

theorem identity (p : 0 < r) (m : ℕ) (s : ℝ) (y : Plane n) :
    RowMoment.diagonal (product b I (scale A r)) (reference E) m ((split b).symm (s,y)) / r^n =
      (⟪tensor b (row I s) (packet A r y),
        (kernel (product b I (scale A r)) (reference E) ^ m)
          (tensor b (row I s) (packet A r y))⟫_ℂ).re := by
  rw [RowMoment.diagonal,lift b A p,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← mul_assoc,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.re_ofReal_mul]
  field_simp

theorem mark (p : 0 < r) (f g : Dom I) (y : Plane n) :
    (⟪tensor b f (packet A r y),tensor b g (packet A r y)⟫_ℂ).re =
      (⟪f,g⟫_ℂ).re * (unitMass (Plane n) * volume.real A.region) := by
  rw [SectionTensor.dot,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,PlanePacket.square A p]
  change (⟪f,g⟫_ℂ * Complex.ofReal _).re = _
  rw [mul_comm,Complex.re_ofReal_mul,mul_comm]; rfl

theorem limit (u : y ∈ (reference (Plane n)).region) (I : Window ℝ) (m : ℕ) (s : ℝ) :
    Tendsto (fun r : ℝ => RowMoment.diagonal (product b I (scale A r)) (reference E) m
      ((split b).symm (s,y)) / r^n) atTop
      (𝓝 (RowMoment.diagonal I (band y) m s * (unitMass (Plane n) * volume.real A.region))) := by
  have t := (propagate b A u m (row I s)).const_mul (‖row I s‖ * ‖row A 0‖)
  rw [mul_zero] at t
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
  rw [identity b A p,RowMoment.diagonal,← mark b A p,Real.norm_eq_abs,
    ← Complex.sub_re,← inner_sub_right]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
  rw [SectionTensor.norm,PlanePacket.norm A p]

end Continuum.PacketPowers
