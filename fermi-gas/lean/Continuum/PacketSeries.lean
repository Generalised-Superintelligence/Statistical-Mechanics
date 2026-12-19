module

public import Continuum.PacketProducts

/-!
# Directional Fourier expansions with a summable first moment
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
open Continuum.PlaneShell (Covers skin)
open Continuum.PacketBound (Small budget)
open Continuum.PlaneExpectation (test)
open Continuum.PacketProducts (Bound)
namespace Continuum.PacketSeries

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D Γ : Window E} {T S U : Dom D →L[ℂ] Dom D}
variable {A B m : ℝ} {v : Finset E}

variable {ι : Type*} {c : ι → ℂ} {a : ι → E}

theorem scaled (z : ℂ) (T S : Dom D →L[ℂ] Dom D) : (z • T)*S = z • (T*S) := rfl

theorem multiplied (z : ℂ) (T S : Dom D →L[ℂ] Dom D) : T*(z • S) = z • (T*S) := by
  apply ContinuousLinearMap.ext
  intro f
  exact map_smul T z (S f)

theorem commutator (k : HasSum (fun i => c i • mode D (a i)) S)
    (Γ : Window E) (T : Dom D →L[ℂ] Dom D) :
    HasSum (fun i => c i * defect (expectation D Γ) (mode D (a i)) T)
      (defect (expectation D Γ) S T) := by
  have p := ((k.mul_right T).mapL (test D Γ)).sub ((k.mul_left T).mapL (test D Γ))
  refine p.congr_fun fun i => ?_
  rw [scaled,multiplied,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
  rfl

theorem series (k : HasSum (fun i => c i • mode D (a i)) S)
    (h : HasSum (fun i => ‖c i‖*(1+‖a i‖)) A) : Bound S A := by
  constructor
  · refine k.norm_le_of_bounded h fun i => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((PhaseModulation.bound _ _).trans
      (le_add_of_nonneg_right (norm_nonneg _))) (norm_nonneg _)
  · intro T m l p
    have r := (k.mul_left T).mapL (ContinuousLinearMap.apply ℂ (Dom D) (plane D p))
    refine r.norm_le_of_bounded (h.mul_right m) fun i => ?_
    rw [apply_apply,multiplied,smul_apply,norm_smul,mul_assoc]
    have e := PacketBound.mode_right l (a i) p
    exact mul_le_mul_of_nonneg_left (e.trans (le_mul_of_one_le_left (PacketBound.nonneg l)
      (le_add_of_nonneg_right (norm_nonneg _)))) (norm_nonneg _)
  intro T m Γ v l q
  refine (commutator k Γ T).norm_le_of_bounded (h.mul_right _) fun i => ?_
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (PacketBound.shift l q _) (norm_nonneg _)

end Continuum.PacketSeries
