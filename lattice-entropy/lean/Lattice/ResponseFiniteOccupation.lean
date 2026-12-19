module

public import Lattice.ResponseFiniteTrace
public import Lattice.SiteTilt
public import Lattice.SectorInverseTilt

/-!
# Exact finite occupation slope and Poisson trace differences
-/

@[expose] public section
noncomputable section
open scoped Classical InnerProductSpace
open UnitAddTorus
open Lattice.Crystal Lattice.Symbol Lattice.LayerFactor Lattice.LayerResponse
open Lattice.LayerSchur
namespace Lattice.ResponseFinite

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}



theorem restrict_occupation (ha : Occupation a) (S : Finset (d → ℤ)) :
    restrict S (LatticeFourier.op ha) = compression (coeff a) S := by
  ext i j
  change ⟪LatticeFourier.point i.val,LatticeFourier.op ha (LatticeFourier.point j.val)⟫_ℂ =
    coeff a (j.val-i.val)
  exact LatticeFourier.entry ha _ _

theorem restrict_occupation_tilt (ha : Occupation a) (S : Finset (d → ℤ)) (z : ℂ) :
    restrict S (SectorInverse.tilt (LatticeFourier.op ha) z) =
      SiteTilt.M (compression (coeff a) S) z := by
  change restrict S (1+(Complex.exp z-1) • LatticeFourier.op ha) = _
  rw [restrict_add,restrict_one,restrict_smul,restrict_occupation]
  rfl

theorem restrict_occupation_derivative (ha : Occupation a) (S : Finset (d → ℤ)) (z : ℂ) :
    restrict S (Complex.exp z • LatticeFourier.op ha) =
      SiteTilt.D (compression (coeff a) S) z := by
  rw [restrict_smul,restrict_occupation]
  rfl

theorem occupation_diagonal_unit (ha : Occupation a) (S : Finset (d → ℤ))
    {z : ℂ} (p : |z.im| < Real.pi) :
    IsUnit (diagonal (P S) (SectorInverse.tilt (LatticeFourier.op ha) z)) :=
  SectorInverse.padded_isUnit
    (SectorInverse.sector_tilt
      (ContinuousLinearMap.isSelfAdjoint_iff'.mpr (LatticeFourier.selfAdjoint ha))
      (LatticeFourier.effect ha) p)
    (ContinuousLinearMap.isSelfAdjoint_iff'.mp (SiteMask.selfAdjoint _))
    (SiteMask.square _) (SectorInverse.margin_le_rotation p)

theorem occupation_trace_difference (ha : Occupation a) (S E : Finset (d → ℤ))
    (h : Disjoint S E) {z : ℂ} (p : |z.im| < Real.pi) :
    let A := SectorInverse.tilt (LatticeFourier.op ha) z
    let D := Complex.exp z • LatticeFourier.op ha
    IsUnit (restrict E (Schur (P S) A)) ∧
      Matrix.trace ((restrict (S∪E) A)⁻¹ * restrict (S∪E) D) -
        Matrix.trace ((restrict S A)⁻¹ * restrict S D) =
      Matrix.trace ((restrict E (Schur (P S) A))⁻¹ *
        restrict E (LayerResponse.tangent (P S) A D)) := by
  have k (T : Finset (d → ℤ)) : IsUnit (restrict T (SectorInverse.tilt (LatticeFourier.op ha) z)) := by
    rw [restrict_occupation_tilt]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (SiteTilt.occupation_invertible ha T p)
  exact trace_difference S E h _ _ (occupation_diagonal_unit ha S p) (k S) (k (S∪E))

theorem occupation_atom_difference (ha : Occupation a) (S E : Finset (d → ℤ))
    (h : Disjoint S E) {y : ℝ} (p : 0 < y) (u : ℝ) :
    let z := SiteTilt.field y u
    let A := SectorInverse.tilt (LatticeFourier.op ha) z
    let D := Complex.exp z • LatticeFourier.op ha
    SiteTrace.trace ha (PoissonTest.atom y u) (S∪E) -
      SiteTrace.trace ha (PoissonTest.atom y u) S =
      (Matrix.trace ((restrict E (Schur (P S) A))⁻¹ *
        restrict E (LayerResponse.tangent (P S) A D))).im := by
  have e := SiteTilt.angle p u
  have q : |(SiteTilt.field y u).im| < Real.pi := by
    rw [abs_of_pos e.1]
    exact e.2
  have t := (occupation_trace_difference ha S E h q).2
  have w := congrArg Complex.im t
  rw [Complex.sub_im,restrict_occupation_tilt,restrict_occupation_derivative,
    restrict_occupation_tilt,restrict_occupation_derivative,
    ← SiteTilt.occupation_trace ha (S∪E) p u,← SiteTilt.occupation_trace ha S p u] at w
  exact w

end Lattice.ResponseFinite
