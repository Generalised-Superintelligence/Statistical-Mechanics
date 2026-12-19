module

public import Lattice.CrossCoolingMean
public import Lattice.LevelCooling

/-!
# Linear cooling error for shift-averaged particle-number variance

A regular level chart controls the occupation distance in L¹. Combining
this with the spectral Lipschitz estimate gives an area-normalized
error proportional to the product of linear size and temperature.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory UnitAddTorus
open scoped Classical Lattice.Symbol Lattice.Angular
open Lattice.Symbol Lattice.Surface Lattice.Rescale Lattice.ConvexSample
open Continuum.ThresholdBand
namespace Lattice.CrossCooling

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)}
  {g : UnitAddTorus d → ℝ} {K r : ℝ}

theorem cooling_bound (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (a : Chart volume σ S g (ThresholdVariance.shift g) K r)
    (hK : 2 ≤ K) {T R : ℝ} (hT : 0 < T) (hR : 0 < R) :
    |areaInv d R * Surface.average (FermiDirac.fermi g T) (sites bnd R) -
      areaInv d R * Surface.average (LevelCooling.cold g) (sites bnd R)| ≤
      2 * volume.real D * LevelCooling.constant a * R * T := by
  have h := average_difference op bnd (FermiDirac.admissible a hT)
    (LevelCooling.cold_admissible a) hR
  refine h.trans ?_
  have v := mul_le_mul_of_nonneg_left (LevelCooling.distance_bound a hK hT)
    (show 0 ≤ 2 * volume.real D * R by positivity)
  exact v.trans (le_of_eq (by ring))

#print axioms cooling_bound

end Lattice.CrossCooling
