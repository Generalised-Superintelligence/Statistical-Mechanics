module

public import Lattice.OuterSchur

/-!
# Complement identity for a filled Fermi sea

The inverse of the full counting operator at z is the counting operator
at -z. The exterior Schur complement therefore becomes the inverse of
the finite tilted matrix, with the differentiated response at -z.
-/

@[expose] public section
noncomputable section
open scoped Classical lp InnerProductSpace ComplexConjugate
open Filter Topology MeasureTheory ContinuousLinearMap UnitAddTorus
open Lattice.LayerFactor Lattice.LayerSchur Lattice.LayerResponse Lattice.SectorInverse
namespace Lattice.OuterSchur

variable {G : Type*}

theorem tilt_projection_right {T : Operator G} (p : T*T=T) (z : ℂ) :
    tilt T z * T = Complex.exp z • T := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : T (T x)=T x := DFunLike.congr_fun p x
  change T x + (Complex.exp z-1) • T (T x) = Complex.exp z • T x
  rw [hx,sub_smul,one_smul]
  abel

theorem tilt_projection_left {T : Operator G} (p : T*T=T) (z : ℂ) :
    T * tilt T z = Complex.exp z • T := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : T (T x)=T x := DFunLike.congr_fun p x
  change T (x + (Complex.exp z-1) • T x) = Complex.exp z • T x
  rw [map_add,map_smul,hx,sub_smul,one_smul]
  abel

theorem inverse_tilt_derivative {T : Operator G} (p : T*T=T) (z : ℂ)
    (h : tilt T (-z) * tilt T z = 1) :
    tilt T (-z) * (Complex.exp z • T) * tilt T (-z) = Complex.exp (-z) • T := by
  rw [← tilt_projection_right p z,← mul_assoc (tilt T (-z)) (tilt T z) T,h,one_mul,
    tilt_projection_left p (-z)]

theorem restrict_tilt (E : Finset G) [DecidableEq G] (T : Operator G) (z : ℂ) :
    restrict E (tilt T z) = 1+(Complex.exp z-1) • restrict E T := by
  rw [tilt,ResponseFinite.restrict_add,restrict_one,ResponseFinite.restrict_smul]

variable {d : Type*} [Fintype d]
open Symbol LatticeFourier

theorem projection_square {Γ : Set (UnitAddTorus d)} (m : MeasurableSet Γ) :
    op (sea m) * op (sea m) = op (sea m) := projection m

theorem filled_tilt_inverse {Γ : Set (UnitAddTorus d)} (m : MeasurableSet Γ) (z : ℂ) :
    tilt (op (sea m)) z * tilt (op (sea m)) (-z) = 1 ∧
      tilt (op (sea m)) (-z) * tilt (op (sea m)) z = 1 := by
  rw [← filled_exp m z,← filled_exp m (-z)]
  have h : (-z) • op (sea m) = -(z • op (sea m)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [smul_apply,neg_apply,neg_smul]
  rw [h]
  exact ⟨(exp_inverse _).2,(exp_inverse _).1⟩

theorem exterior_unit (E : Finset (d → ℤ)) {Γ : Set (UnitAddTorus d)} (m : MeasurableSet Γ)
    {z : ℂ} (hz : |z.im| < Real.pi) : IsUnit (diagonal (outside E) (tilt (op (sea m)) z)) :=
  padded_isUnit (sector_tilt (ContinuousLinearMap.isSelfAdjoint_iff'.mpr (selfAdjoint (sea m)))
    (effect (sea m)) hz) (ContinuousLinearMap.isSelfAdjoint_iff'.mp (SiteMask.selfAdjoint _))
      (SiteMask.square _) (margin_le_rotation hz)

theorem restrict_filled (E : Finset (d → ℤ)) {Γ : Set (UnitAddTorus d)} (m : MeasurableSet Γ) :
    restrict E (op (sea m)) = Lattice.Crystal.compression (coeff (filled Γ)) E := by
  ext i j
  change ⟪LatticeFourier.point i.val,op (sea m) (LatticeFourier.point j.val)⟫_ℂ = _
  exact LatticeFourier.entry (sea m) i.val j.val

/-- Eliminate every site outside the finite set in the tilted Fermi projection. -/
theorem filled_outer_inverse (E : Finset (d → ℤ)) {Γ : Set (UnitAddTorus d)} (m : MeasurableSet Γ)
    {z : ℂ} (hz : |z.im| < Real.pi) :
    restrict E (Schur (outside E) (tilt (op (sea m)) z)) =
      (1+(Complex.exp (-z)-1) • Lattice.Crystal.compression (coeff (filled Γ)) E)⁻¹ := by
  have h := filled_tilt_inverse m z
  rw [restrict_outer_inverse E h.1 h.2 (exterior_unit E m hz),restrict_tilt,restrict_filled E m]

theorem filled_outer_unit (E : Finset (d → ℤ)) {Γ : Set (UnitAddTorus d)} (m : MeasurableSet Γ)
    {z : ℂ} (hz : |z.im| < Real.pi) :
    IsUnit (restrict E (Schur (outside E) (tilt (op (sea m)) z))) := by
  have h := filled_tilt_inverse m z
  exact IsUnit.of_mul_eq_one _ (restrict_inverse_product E h.1 h.2 (exterior_unit E m hz))

theorem filled_outer_derivative (E : Finset (d → ℤ)) {Γ : Set (UnitAddTorus d)}
    (m : MeasurableSet Γ) {z : ℂ} (hz : |z.im| < Real.pi) :
    HasDerivAt (fun w : ℂ => Schur (outside E) (tilt (op (sea m)) w))
      (tangent (outside E) (tilt (op (sea m)) z) (Complex.exp z • op (sea m))) z := by
  apply ResponseDerivative.schur_derivative _ _ (exterior_unit E m hz)
  exact HasDerivAt.const_add 1 (((Complex.hasDerivAt_exp z).sub_const 1).smul_const (op (sea m)))

/-- Exact compressed first variation of the exterior Schur complement. -/
theorem filled_outer_tangent (E : Finset (d → ℤ)) {Γ : Set (UnitAddTorus d)} (m : MeasurableSet Γ)
    {z : ℂ} (hz : |z.im| < Real.pi) :
    let C := Lattice.Crystal.compression (coeff (filled Γ)) E
    let R := (1+(Complex.exp (-z)-1) • C)⁻¹
    restrict E (tangent (outside E) (tilt (op (sea m)) z) (Complex.exp z • op (sea m))) =
      R * (Complex.exp (-z) • C) * R := by
  have h := filled_tilt_inverse m z
  dsimp only
  rw [restrict_outer_tangent E h.1 h.2 (exterior_unit E m hz),
    inverse_tilt_derivative (projection_square m) z h.2,
    ResponseFinite.restrict_smul,restrict_tilt,restrict_filled E m]

/-- Trace of the logarithmic derivative after exterior elimination. The
result is the trace of the spectral response at the complementary field. -/
theorem filled_outer_trace (E : Finset (d → ℤ)) {Γ : Set (UnitAddTorus d)} (m : MeasurableSet Γ)
    {z : ℂ} (hz : |z.im| < Real.pi) :
    let C := Lattice.Crystal.compression (coeff (filled Γ)) E
    let R := (1+(Complex.exp (-z)-1) • C)⁻¹
    Matrix.trace ((restrict E (Schur (outside E) (tilt (op (sea m)) z)))⁻¹ *
      restrict E (tangent (outside E) (tilt (op (sea m)) z) (Complex.exp z • op (sea m)))) =
      Matrix.trace (R * (Complex.exp (-z) • C)) := by
  have h := filled_tilt_inverse m z
  dsimp only
  rw [restrict_outer_trace (D := Complex.exp z • op (sea m)) E h.1 h.2 (exterior_unit E m hz),
    inverse_tilt_derivative (projection_square m) z h.2,
    ResponseFinite.restrict_smul,restrict_tilt,restrict_filled E m]

end Lattice.OuterSchur
