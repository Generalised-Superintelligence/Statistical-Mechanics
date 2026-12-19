module

public import Continuum.FrameIntegral
public import Continuum.CompressionPair
public import Continuum.WindowResponse

/-!
# Plane waves for the spatial form of the response
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.TraceForm (Has)
open Continuum.TraceDefect (Diagonal Cross defect)
open Continuum.RowOperator (Family)
open Continuum.HilbertRows (Rows)
open Continuum.FourierRows (wave phase)
open Continuum.FourierTrace (transform)
open Continuum.Band (Window Dom kernel)
open Continuum.CompressionPair (pull push)
open Continuum.SpatialMask (mask)
open Continuum.PhaseModulation (shift)
open Continuum.CutTrace (Profile)
open Continuum.SignedDuality (spec weightOf)
open Continuum.DressedProjection (Solves Separates)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.WindowHessian (current overlap)
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
namespace Continuum.PlaneRows

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

def fourier : Dom Γ →L[ℂ] Dom D := transform (Band.finite Γ) (Band.finite D)

def projection := fourier D Γ ∘L adjoint (fourier D Γ)

def plane (p : E) : Dom D :=
  let _ : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr (Band.finite D).ne
  FiniteKernel.row (volume.restrict D.region) (KernelProduct.reverse FourierRows.bounded) p

def radius := Real.sqrt (volume.real D.region * CountKernel.unitMass E)

theorem amplitude (p : E) : plane D p =ᵐ[volume.restrict D.region] fun x => wave x p := by
  let _ : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr (Band.finite D).ne
  refine (FiniteKernel.row_finite _ (KernelProduct.reverse FourierRows.bounded) p).coeFn_toLp.trans ?_
  exact ae_of_all _ fun x => by simp [KernelProduct.flip]

theorem square : SquareSum.Finite (fourier D Γ) :=
  SquareSum.from_gram (spec D Γ)

theorem length (p : E) : ‖plane D p‖ = radius D := by
  let _ : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr (Band.finite D).ne
  have k : 0 ≤ CountKernel.unitMass E := by unfold CountKernel.unitMass; positivity
  rw [radius,← Real.sqrt_sq (norm_nonneg (plane D p)),← HilbertRows.square]
  congr 1
  have e : (∫ x in D.region, ‖plane D p x‖^2) =
      ∫ _ in D.region, CountKernel.unitMass E := by
    apply integral_congr_ae
    filter_upwards [amplitude D p] with x v
    rw [v,FourierRows.amplitude,Real.sq_sqrt k]
  rw [e,setIntegral_const,smul_eq_mul]

theorem rows : Rows (adjoint (fourier D Γ)) (plane D) := by
  let _ : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr (Band.finite D).ne
  let _ : IsFiniteMeasure (volume.restrict Γ.region) :=
    isFiniteMeasure_restrict.mpr (Band.finite Γ).ne
  intro f
  change adjoint (FiniteKernel.operator _ _ FourierRows.bounded) f =ᵐ[_] _
  rw [KernelProduct.adjoint_eq]
  exact RowOperator.realizes (FiniteKernel.family _ _ (KernelProduct.reverse FourierRows.bounded)) f

theorem separable : TopologicalSpace.SeparableSpace (Dom D) := by
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Dom D) := Lp.SecondCountableTopology
  infer_instance

theorem mem : MemLp (plane D) 2 (volume.restrict Γ.region) := by
  let _ : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr (Band.finite D).ne
  let _ : IsFiniteMeasure (volume.restrict Γ.region) :=
    isFiniteMeasure_restrict.mpr (Band.finite Γ).ne
  let _ := separable D
  exact FrameIntegral.mem (FiniteKernel.family _ _ (KernelProduct.reverse FourierRows.bounded))

def expectation (S : Dom D →L[ℂ] Dom D) :=
  ∫ p in Γ.region, ⟪plane D p,S (plane D p)⟫_ℂ

theorem diagonal : Diagonal (projection D Γ) (expectation D Γ) := by
  let _ := separable D
  have h := FrameIntegral.diagonal (rows D Γ) (mem D Γ)
  rw [adjoint_adjoint] at h
  exact h

end Continuum.PlaneRows
