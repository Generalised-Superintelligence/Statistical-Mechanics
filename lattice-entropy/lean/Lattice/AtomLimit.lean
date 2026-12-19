module

public import Lattice.ChargeComparisonTested
public import Lattice.ResponseFiniteOccupation
public import Lattice.ResponseLimitTrace

/-!
# From finite spectral increments to a single layer response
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
namespace Lattice.AtomLimit

variable {d : Type*} [Fintype d]
variable {a : UnitAddTorus d → ℝ} {y : ℝ}

def value (ha : Occupation a) (E : Finset (d → ℤ)) (N : Set (d → ℤ)) (z : ℂ) : ℝ :=
  (traceResponse E (mask N) (tilt (op ha) z) (Complex.exp z • op ha)).im

theorem limit (ha : Occupation a) (E : Finset (d → ℤ)) {N : Set (d → ℤ)}
    {S : ℕ → Finset (d → ℤ)}
    (conv : InsertionLimit.Matches S N) (dis : ∀ n, Disjoint (S n) E)
    (p : 0 < y) (u : ℝ)
    (unit : IsUnit (restrict E (Schur (mask N) (tilt (op ha) (SiteTilt.field y u))))) :
    Tendsto (fun n => ChargeLimit.functional ha (S n) E (PoissonTest.atom y u)) atTop
      (𝓝 (value ha E N (SiteTilt.field y u))) := by
  let z := SiteTilt.field y u
  have v := SiteTilt.angle p u
  have j : |z.im| < Real.pi := by rw [abs_of_pos v.1];exact v.2
  have h := SectorInverse.sector_tilt
    (ContinuousLinearMap.isSelfAdjoint_iff'.mpr (LatticeFourier.selfAdjoint ha))
    (LatticeFourier.effect ha) j
  have e := ResponseLimit.trace_response_limit E (S:=fun n => (S n : Set (d → ℤ)))
    (T:=N) (l:=atTop) conv h (SectorInverse.margin_le_rotation j)
    (Complex.exp z • op ha) unit
  exact (Complex.continuous_im.continuousAt.tendsto.comp e).congr
    (fun n => (ResponseFinite.occupation_atom_difference ha _ E (dis n) p u).symm)

#print axioms limit

end Lattice.AtomLimit
