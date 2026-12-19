module

public import Lattice.LayerResponse
public import Lattice.LayerSlopeVector

/-!
# The Pick sign for finite lattice response matrices

Restriction to a finite set equals compression by its canonical
zero-extension isometry. The infinite operator Pick theorem therefore
applies to the finite response and its compressed derivative.
-/

@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate InnerProductSpace Classical
open NormedSpace

namespace Lattice.ResponseSign

open Lattice.LayerResponse Lattice.LayerSlope Lattice.SiteMask

variable {ι : Type*}

theorem restrict_eq [DecidableEq ι] (E : Finset ι) (A : LayerFactor.Operator ι) :
    restrict E A = latticeCompression A (embed E).toContinuousLinearMap := by
  ext i j
  rw [lattice_entry]
  change restrict E A i j = ⟪embed E (EuclideanSpace.basisFun E ℂ i),
    A (embed E (EuclideanSpace.basisFun E ℂ j))⟫_ℂ
  rw [embed_basis, embed_basis]
  rfl

theorem restriction_pick [DecidableEq ι] (G : LayerFactor.Operator ι) (hG : G.IsPositive) (hC : (1-G).IsPositive)
    (E : Finset ι) (z : ℂ) (hz : |z.im| < Real.pi) (ht : 0 ≤ z.im) :
    IsUnit (restrict E (exp (z • G))) ∧
      0 ≤ (Matrix.trace ((restrict E (exp (z • G)))⁻¹ * restrict E (G * exp (z • G)))).im := by
  have h := positive_lattice_pick G hG hC (embed E).toContinuousLinearMap (adjoint_embed E) z hz ht
  rw [← restrict_eq, ← restrict_eq] at h
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr h.1, h.2⟩

theorem restriction_strip_unit [DecidableEq ι] (G : LayerFactor.Operator ι) (hG : G.IsPositive) (hC : (1-G).IsPositive)
    (E : Finset ι) (z : ℂ) (hz : |z.im| < Real.pi) : IsUnit (restrict E (exp (z • G))) := by
  have h := positive_strip_unit_det G hG hC (embed E).toContinuousLinearMap (adjoint_embed E) z hz
  rw [← restrict_eq] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr h

theorem restriction_pick_upper [DecidableEq ι] (G : LayerFactor.Operator ι) (hG : G.IsPositive) (hC : (1-G).IsPositive)
    (E : Finset ι) (z : ℂ) (ht : 0 ≤ z.im) (hp : z.im < Real.pi) :
    IsUnit (restrict E (exp (z • G))) ∧
      0 ≤ (Matrix.trace ((restrict E (exp (z • G)))⁻¹ * restrict E (G * exp (z • G)))).im := by
  exact restriction_pick G hG hC E z (by rwa [abs_of_nonneg ht]) ht

end Lattice.ResponseSign
