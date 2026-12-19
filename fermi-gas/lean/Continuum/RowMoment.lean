module

public import Continuum.BallFibre
public import Continuum.FrameIntegral

/-!
# Trace of a power as a momentum integral of the preceding power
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
namespace Continuum.RowMoment

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

variable (D Γ : Window E)

def diagonal (m : ℕ) (p : E) :=
  (⟪row D p,(kernel D Γ ^ m) (row D p)⟫_ℂ).re

theorem contract (m : ℕ) (f : Dom D) : ‖(kernel D Γ ^ m) f‖ ≤ ‖f‖ := by
  induction m with
  | zero => rw [pow_zero]; exact le_rfl
  | succ m h =>
    rw [pow_succ']
    exact (BandEnergy.contract D Γ _).trans h

theorem bound (m : ℕ) (p : E) :
    ‖diagonal D Γ m p‖ ≤ unitMass E * volume.real D.region := by
  rw [diagonal,Real.norm_eq_abs,← PlaneRow.square D p,sq]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (contract D Γ _ _) (norm_nonneg _)))

theorem finite_row : MemLp (row D) 2 (volume.restrict Γ.region) := by
  let _ : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr (finite D).ne
  let _ : IsFiniteMeasure (volume.restrict Γ.region) := isFiniteMeasure_restrict.mpr (finite Γ).ne
  let _ := PlaneRows.separable D
  exact FrameIntegral.mem (FiniteKernel.family _ _ FourierRows.bounded)

theorem vector (m : ℕ) :
    IntegrableOn (fun p => ⟪row D p,(kernel D Γ ^ m) (row D p)⟫_ℂ) Γ.region := by
  have a := (finite_row D Γ).aestronglyMeasurable
  refine IntegrableOn.of_bound (finite Γ)
    (a.inner ((kernel D Γ ^ m).continuous.comp_aestronglyMeasurable a))
    (unitMass E * volume.real D.region) (ae_of_all _ fun p => ?_)
  rw [← PlaneRow.square D p,sq]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (contract D Γ _ _) (norm_nonneg _))

theorem integrable (m : ℕ) : IntegrableOn (diagonal D Γ m) Γ.region :=
  (vector D Γ m).re

theorem eigen (m : ℕ) (i : (Band.data D Γ).I) :
    (kernel D Γ ^ m) ((Band.data D Γ).basis i) =
      (↑((Band.data D Γ).level i ^ m):ℂ) • (Band.data D Γ).basis i := by
  induction m with
  | zero => rw [pow_zero,pow_zero,Complex.ofReal_one,one_smul];rfl
  | succ m h =>
    rw [pow_succ',pow_succ,Complex.ofReal_mul,mul_smul,← (Band.data D Γ).eigen]
    change kernel D Γ ((kernel D Γ ^ m) ((Band.data D Γ).basis i)) = _
    rw [h,map_smul];rfl

theorem formula (m : ℕ) : Band.trace D Γ (fun x => x^(m+1)) =
    ∫ p in Γ.region, diagonal D Γ m p := by
  have f : HilbertRows.Rows (transform (finite D) (finite Γ)) (row D) := by
    intro g
    filter_upwards [FourierTrace.integral_form (finite D) (finite Γ) g] with p e
    rw [PlaneRow.pairing]
    exact e
  let _ := PlaneRows.separable D
  have h := FrameIntegral.diagonal f (finite_row D Γ) (kernel D Γ ^ m) 1
    (Band.data D Γ).basis
  change HasSum (fun i => ⟪(Band.data D Γ).basis i,
    (kernel D Γ ^ m * kernel D Γ * 1) ((Band.data D Γ).basis i)⟫_ℂ) _ at h
  rw [mul_one,← pow_succ,one_mul] at h
  have a := h.mapL Complex.reCLM
  unfold diagonal
  refine Eq.trans ?_ (integral_re (vector D Γ m)).symm
  unfold Band.trace RenyiTrace.total
  refine HasSum.tsum_eq (a.congr_fun ?_)
  intro i
  rw [eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,(Band.data D Γ).basis.orthonormal.norm_eq_one,
    RCLike.ofReal_one,one_pow,mul_one]
  rfl

end Continuum.RowMoment
