module

public import Continuum.HalfPhase
public import Continuum.PlaneRow
public import Continuum.PlaneRows

/-!
# Trace weights as integrals over the spatial rows
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Classical
open Continuum.Band (Window Dom kernel)
open Continuum.RoundWindow (reference)
open Continuum.SignedDuality (weightOf)
open Continuum.HalfPhase (Test μ square)

namespace Continuum.HalfLocalTrace

local notation "Γ" => (reference ℝ)
local notation "Op" => (Dom Γ →L[ℂ] Dom Γ)

abbrev ν (X : Window ℝ) := volume.restrict X.region

local instance : IsFiniteMeasure μ := HalfPhase.finite
local instance (X : Window ℝ) : IsFiniteMeasure (ν X) :=
  isFiniteMeasure_restrict.mpr (Band.finite X).ne

theorem row_test (x : ℝ) : Test (PlaneRow.row Γ x) := by
  refine ⟨Real.sqrt (CountKernel.unitMass ℝ),Real.sqrt_nonneg _,?_⟩
  filter_upwards [PlaneRow.acts Γ x] with p hp
  rw [hp,RCLike.norm_conj,FourierRows.amplitude]

/-- The localized trace weight is an integral of diagonal matrix
elements against the Fourier evaluation vectors. -/
theorem row_trace (X : Window ℝ) (T : Op) :
    weightOf X Γ T = ∫ x in X.region, ⟪PlaneRow.row Γ x,T (PlaneRow.row Γ x)⟫_ℂ := by
  let _ := PlaneRows.separable Γ
  let V : Dom Γ →L[ℂ] Dom X := FourierTrace.transform (Band.finite Γ) (Band.finite X)
  have hfamily := FiniteKernel.family μ (ν X) (FourierRows.bounded (E := ℝ))
  have hrows : HilbertRows.Rows V (PlaneRow.row Γ) :=
    RowOperator.realizes hfamily
  have hmem : MemLp (PlaneRow.row Γ) 2 (ν X) := FrameIntegral.mem hfamily
  have hd : TraceForm.Has (1 * kernel Γ X * T)
    (∫ x in X.region, ⟪PlaneRow.row Γ x,(T*1) (PlaneRow.row Γ x)⟫_ℂ) :=
      FrameIntegral.diagonal hrows hmem 1 T
  rw [one_mul,mul_one] at hd
  exact TraceForm.unique (TraceForm.right (SignedDuality.represents X Γ) T) hd

#print axioms row_trace

end Continuum.HalfLocalTrace
