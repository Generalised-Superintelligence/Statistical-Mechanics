module

public import Continuum.WaveComparison

/-!
# Continuous trace tests on a bounded band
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
open Continuum.PlaneRows (fourier plane projection radius expectation)
open Continuum.ShiftedBand (mode Shell)
open Metric
namespace Continuum.PlaneExpectation

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

theorem norm (T : Dom D →L[ℂ] Dom D) (p : E) :
    ‖⟪plane D p,T (plane D p)⟫_ℂ‖ ≤ radius D * (‖T‖ * radius D) := by
  have e := (norm_inner_le_norm (𝕜 := ℂ) (plane D p) (T (plane D p))).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
  rwa [PlaneRows.length] at e

theorem integrable (T : Dom D →L[ℂ] Dom D) :
    IntegrableOn (fun p => ⟪plane D p,T (plane D p)⟫_ℂ) Γ.region := by
  let _ : IsFiniteMeasure (volume.restrict Γ.region) :=
    isFiniteMeasure_restrict.mpr (Band.finite Γ).ne
  have a := (PlaneRows.mem D Γ).aestronglyMeasurable
  exact (integrable_const (radius D * (‖T‖ * radius D))).mono'
    (a.inner (T.continuous.comp_aestronglyMeasurable a)) (ae_of_all _ (norm D T))

def linear : (Dom D →L[ℂ] Dom D) →ₗ[ℂ] ℂ where
  toFun := expectation D Γ
  map_add' L R := by
    simp only [expectation,add_apply,inner_add_right]
    exact integral_add (integrable D Γ L) (integrable D Γ R)
  map_smul' z T := by
    simp only [expectation,smul_apply,inner_smul_right,integral_const_mul,RingHom.id_apply,smul_eq_mul]

theorem bound (T : Dom D →L[ℂ] Dom D) :
    ‖expectation D Γ T‖ ≤ (radius D ^ 2 * volume.real Γ.region) * ‖T‖ := by
  refine (norm_setIntegral_le_of_norm_le_const (Band.finite Γ) (fun p _ => norm D T p)).trans ?_
  exact le_of_eq (by ring)

def test : (Dom D →L[ℂ] Dom D) →L[ℂ] ℂ :=
  (linear D Γ).mkContinuous _ (bound D Γ)

theorem translate (a p : E) : mode D a (plane D p) = plane D (p+a) := by
  apply Lp.ext
  filter_upwards [PhaseModulation.action a (plane D p),PlaneRows.amplitude D p,
    PlaneRows.amplitude D (p+a)] with x s t u
  change shift a (plane D p) x = _
  rw [s,t,u,wave,wave,phase,phase,phase,inner_add_right,neg_add,Complex.ofReal_add,add_mul,
    Complex.exp_add,real_inner_comm a x]
  ring

theorem inverse (a : E) : adjoint (mode D a) = mode D (-a) := by
  apply ContinuousLinearMap.ext
  intro x
  have h := (ShiftedBand.unit D a).1 (mode D (-a) x)
  rw [ShiftedBand.inverse] at h
  exact h

end Continuum.PlaneExpectation
