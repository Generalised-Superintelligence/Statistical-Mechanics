module

public import Continuum.PlaneRow

/-!
# Norm control by the Fourier energy in a band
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
namespace Continuum.BandEnergy

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
variable {X Γ : Window E} {α r s t L : ℝ} {w : Fin (n+1) → ℝ}
variable {I J : Window ℝ} {A B : Window (Plane n)}
variable {f h : Dom I} {g k : Dom A} {y : Plane n}

theorem operator (D Γ : Window E) :
    ‖transform (finite D) (finite Γ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact FourierContraction.contraction D.measurable _ _ f

theorem compressed (D Γ : Window E) (f : Dom D) :
    ‖kernel D Γ f‖ ≤ ‖transform (finite D) (finite Γ) f‖ := by
  rw [kernel,FourierTrace.correlation,ContinuousLinearMap.comp_apply]
  nth_rw 1 [← one_mul ‖transform (finite D) (finite Γ) f‖]
  exact (adjoint (transform (finite D) (finite Γ))).le_of_opNorm_le
    (by rw [adjoint.norm_map]; exact operator D Γ) _

theorem contract (D Γ : Window E) (f : Dom D) : ‖kernel D Γ f‖ ≤ ‖f‖ :=
  (compressed D Γ f).trans (FourierContraction.contraction D.measurable _ _ f)

theorem cost (D Γ : Window E) (f : Dom D) :
    ‖kernel D Γ f‖^2 ≤ ∫ p in Γ.region, ‖value f p‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (compressed D Γ f) 2).trans_eq ?_
  rw [← HilbertRows.square]
  exact integral_congr_ae ((FourierTrace.integral_form _ _ f).mono fun _ e =>
    congrArg (fun z : ℂ => ‖z‖^2) e)

theorem missing (D Γ : Window E) (f : Dom D) :
    ‖kernel D Γ f - f‖^2 ≤ ‖f‖^2 - ∫ p in Γ.region, ‖value f p‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),Band.diagonal]
  change ‖kernel D Γ f‖^2 - 2 * (Complex.ofReal (∫ p in Γ.region, ‖value f p‖^2)).re + ‖f‖^2 ≤ _
  rw [Complex.ofReal_re]
  linarith only [cost D Γ f]

theorem compare (D Γ Δ : Window E) (f : Dom D) :
    ‖kernel D Γ f - kernel D Δ f‖ ≤
      ‖kernel D (Band.diff Γ Δ) f‖ + ‖kernel D (Band.diff Δ Γ) f‖ := by
  rw [← sub_apply,Band.subtract,sub_apply]
  exact norm_sub_le _ _

end Continuum.BandEnergy
