module

public import Lattice.AtomLimit
public import Lattice.LayerElimination
public import Lattice.ResponseSign

/-!
# Positivity of every finite change along a partially filled layer
-/

@[expose] public section
noncomputable section
open scoped Classical InnerProductSpace
open Filter Topology MeasureTheory
open Lattice.LayerFactor (layer strict)
open Lattice.LayerSchur (Schur)
open Lattice.LayerResponse (restrict tangent)
open Lattice.SectorInverse (tilt)
open Lattice.ResponseLimit (traceResponse)
open Lattice.SiteMask (mask)
open Lattice.LatticeFourier (op)
open Lattice.Symbol (Occupation sea)
open Lattice.LayerElimination
namespace Lattice.TangentSign

variable {d : Type*} [Fintype d] {S : Set (UnitAddTorus d)}

theorem sign (m : MeasurableSet S) (φ : (d → ℤ) →+ ℝ) (E : Finset (d → ℤ))
    (h : ∀ x ∈ E, φ x = 0) (z : ℂ) (p : 0 ≤ z.im) (b : z.im < Real.pi) :
    IsUnit (restrict E (Schur (mask (strict φ)) (tilt (op (sea m)) z))) ∧
    0 ≤ AtomLimit.value (sea m) E (strict φ) z := by
  have e : (E : Set (d → ℤ)) ⊆ layer φ := fun _ hx => h _ hx
  have h0 : |z.im| < Real.pi := by rwa [abs_of_nonneg p]
  unfold AtomLimit.value ResponseLimit.traceResponse SectorInverse.tilt
  rw [schur_restriction m φ E e z h0, tangent_restriction m φ E e z h0]
  exact ResponseSign.restriction_pick_upper (compressed m φ) (compressed_positive m φ)
    (compressed_complement_positive m φ) E z p b

/-- Finite pieces of the strict half-space supply a common exhaustion for all
Poisson tests. No rationality hypothesis is imposed on the layer normal. -/
theorem tested (m : MeasurableSet S) : ChargeComparison.Tested m := by
  intro φ E h
  let N := strict φ
  let A := InsertionLimit.approx N
  have hN : 0 ∉ N := by simp [N,strict]
  have matchA := InsertionLimit.approx_matches hN
  have dis : ∀ n, Disjoint (A n) E := by
    intro n
    apply Finset.disjoint_left.mpr
    intro x hx ax
    exact (show φ x < 0 from (Finset.mem_filter.mp hx).2.1).ne (h x ax)
  refine ⟨A,matchA,dis,?_⟩
  intro y u p
  have s := SiteTilt.angle p u
  have v := sign m φ E h (SiteTilt.field y u) s.1.le s.2
  exact ⟨_,v.2,AtomLimit.limit (sea m) E matchA dis p u v.1⟩

#print axioms sign
#print axioms tested

end Lattice.TangentSign
