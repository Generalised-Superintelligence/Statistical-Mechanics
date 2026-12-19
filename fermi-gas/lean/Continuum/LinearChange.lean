module

public import Continuum.ScalarChange

/-!
# Affine covariance of the entropy excess
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (test price)
open Continuum.RankBound (Cost)
open Continuum.CutTrace (Represents)
open Continuum.MixedReduction (Functional)
open Continuum.VarianceResolvent (variance)
open Continuum.EntropyBudget (Controlled)
open Continuum.Band (Window Dom kernel)
open Continuum.OrthogonalJoin (embed)
open scoped NNReal Pointwise ENNReal
open Continuum.Band (data)
open Continuum.UnitShell (tile)
open Continuum.ScaledMixed (scale)
open Continuum.CountKernel (unitMass)
open Continuum.TraceExcess (value excess weight)
open Continuum.VolumeTransport (Valid pull)
open Continuum.FourierRows (wave)
namespace Continuum.LinearChange

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable (L : E ≃ₗ[ℝ] E)

def action : E ≃ᵐ E := L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

def image (D : Window E) : Window E where
  region := L '' D.region
  measurable := (action L).measurableSet_image.mpr D.measurable
  bounded := D.bounded.image L.toContinuousLinearEquiv.toContinuousLinearMap

omit [MeasurableSpace E] [BorelSpace E] in
theorem nonsingular : LinearMap.det L.toLinearMap ≠ 0 := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  rw [← LinearMap.det_toMatrix b]
  exact (L.isUnit_det b b).ne_zero

theorem valid (D : Window E) :
    Valid D (image L D) (action L) (Real.sqrt |LinearMap.det L.toLinearMap|) := by
  have p := abs_pos.mpr (nonsingular L)
  refine ScalarChange.restricted rfl (Real.sqrt_pos.mpr p) ?_
  rw [Real.sq_sqrt p.le,← abs_inv]
  exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume (nonsingular L)

omit [MeasurableSpace E] [BorelSpace E] in
theorem bijective : Function.Bijective (LinearMap.adjoint L.toLinearMap) := by
  suffices i : Function.Injective (LinearMap.adjoint L.toLinearMap) from
    ⟨i,LinearMap.injective_iff_surjective.mp i⟩
  intro x y h
  apply ext_inner_right ℝ
  intro z
  obtain ⟨a,rfl⟩ := L.surjective z
  change ⟪x,L.toLinearMap a⟫_ℝ = ⟪y,L.toLinearMap a⟫_ℝ
  rw [← LinearMap.adjoint_inner_left,← LinearMap.adjoint_inner_left,h]

def dual : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective _ (bijective L)

omit [MeasurableSpace E] [BorelSpace E] in
theorem determinant :
    LinearMap.det (dual L).toLinearMap = LinearMap.det L.toLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  change LinearMap.det (LinearMap.adjoint L.toLinearMap) = _
  rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose,LinearMap.det_toMatrix]
  rfl

theorem transfer (p : 0 < α) (D Γ : Window E) :
    value α (image L D) Γ = value α D (image (dual L) Γ) := by
  have v := valid (dual L) Γ
  rw [determinant] at v
  exact DualChange.transfer (valid L D) v (fun x y => LinearMap.adjoint_inner_left _ _ _) p

theorem affine (p : 0 < α) (D Γ : Window E) (x y : E) :
    value α (Band.move (image L D) x) (Band.move Γ y) = value α D (image (dual L) Γ) := by
  rw [TraceExcess.move p,TraceExcess.exchange p,TraceExcess.move p,TraceExcess.exchange p,
    transfer L p]

end Continuum.LinearChange
