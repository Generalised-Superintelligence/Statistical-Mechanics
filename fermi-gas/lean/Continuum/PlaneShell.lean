module

public import Continuum.PlaneExpectation

/-!
# Bounding a shifted trace by the shell of crossing frequencies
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
namespace Continuum.PlaneShell

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

def skin (v : Finset E) := v.card * volume.real (closedBall (0:E) 2)
def Covers (Γ : Window E) (v : Finset E) :=
  ∀ y ∈ frontier Γ.region, ∃ x ∈ v, dist y x ≤ 1

theorem skin_nonneg (v : Finset E) : 0 ≤ skin v := by unfold skin; positivity

theorem translation (a : E) (T : Dom D →L[ℂ] Dom D) :
    expectation D Γ (T*mode D a) = expectation D (Band.move Γ a) (mode D a*T) := by
  unfold expectation
  rw [← integral_indicator Γ.measurable,← integral_indicator (Band.move Γ a).measurable,
    ← integral_sub_right_eq_self
      (Γ.region.indicator (fun p => ⟪plane D p,(T*mode D a) (plane D p)⟫_ℂ)) a]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only
  by_cases h : p-a ∈ Γ.region
  · rw [indicator_of_mem h,indicator_of_mem (show p ∈ (Band.move Γ a).region from h)]
    change ⟪plane D (p-a),T (mode D a (plane D (p-a)))⟫_ℂ =
      ⟪plane D p,mode D a (T (plane D p))⟫_ℂ
    rw [PlaneExpectation.translate,sub_add_cancel,← adjoint_inner_left (mode D a),PlaneExpectation.inverse,
      PlaneExpectation.translate,sub_eq_add_neg]
  rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ (Band.move Γ a).region from h)]

variable {Γ D} {a : E} {v : Finset E}

theorem volume_bound (h : Covers Γ v) (p : ‖a‖ ≤ 1) {S : Set E} (w : S ⊆ Shell Γ a) :
    volume.real S ≤ skin v := by
  have u : S ⊆ ⋃ x ∈ v, closedBall x 2 := by
    intro x hx
    obtain ⟨y,i,j⟩ := UnitShell.crosses Γ p (w hx)
    obtain ⟨z,b,c⟩ := h y i
    exact mem_iUnion₂.mpr ⟨z,b,mem_closedBall.mpr (by linarith [dist_triangle x y z])⟩
  have k : volume (⋃ x ∈ v, closedBall x 2) ≠ ⊤ :=
    (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun x _ =>
      (isBounded_closedBall.measure_lt_top)) |>.ne
  refine (measureReal_mono u k).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  simp only [Measure.addHaar_real_closedBall_center,Finset.sum_const,nsmul_eq_mul,skin,le_refl]

theorem difference (D : Window E) (Γ Δ : Window E) (T : Dom D →L[ℂ] Dom D) :
    expectation D Γ T - expectation D Δ T =
      expectation D (Band.diff Γ Δ) T - expectation D (Band.diff Δ Γ) T := by
  have x : (Band.diff Γ Δ).region = Γ.region \ (Γ.region ∩ Δ.region) := by
    change Γ.region \ Δ.region = _
    grind
  have y : (Band.diff Δ Γ).region = Δ.region \ (Γ.region ∩ Δ.region) := by
    change Δ.region \ Γ.region = _
    grind
  unfold expectation
  have m := Γ.measurable.inter Δ.measurable
  rw [x,y,setIntegral_sdiff m (PlaneExpectation.integrable D Γ T) inter_subset_left,
    setIntegral_sdiff m (PlaneExpectation.integrable D Δ T) inter_subset_right]
  abel

end Continuum.PlaneShell
