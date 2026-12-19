module

public import Lattice.LevelCold
public import Lattice.CrossDifference

@[expose] public section
noncomputable section

open MeasureTheory Set Real UnitAddTorus
open scoped Classical RealInnerProductSpace Lattice.Symbol Lattice.Angular
open Continuum.Directions Continuum.GeometricExpansion Continuum.ThresholdBand
open Continuum.SinhWindow Continuum.ThermalKernel
open Continuum.FirstVariation Continuum.Dilation
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.Atoms
namespace Lattice.CrossLeading

variable {d : Type*} [Fintype d]
  {X : Type*} [MeasurableSpace X]

/-- The logarithmic coefficient computed from the chart's normal measure
is the normal-width integral in the finite-temperature adjustment. -/
theorem leading_eq (σ : Measure X) [IsFiniteMeasure σ]
    (S : Surface X (EuclideanSpace ℝ d))
    (ν : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure ν] :
    leading (LevelCold.normals σ S) ν =
      (2/π) * ∫ u, width ν (S.normal u) ∂σ := by
  unfold leading Continuum.CauchyPair.factor Continuum.CauchyPair.slope LevelCold.normals
  have hm : AEStronglyMeasurable (fun u : Sphere (EuclideanSpace ℝ d) => width ν (u : EuclideanSpace ℝ d))
      (σ.map (LevelCold.normalMap S)) :=
    ((width_continuous ν).comp continuous_subtype_val).aestronglyMeasurable
  rw [integral_map (LevelCold.normalMap_measurable S).aemeasurable hm]
  rfl

variable {σ : Measure X} [IsFiniteMeasure σ]
  {S : Surface X (EuclideanSpace ℝ d)}
  {g : UnitAddTorus d → ℝ} {K r : ℝ}
variable (a : Chart volume σ S g (ThresholdVariance.shift g) K r)

include a in
omit [IsFiniteMeasure σ] in
/-- The level-coordinate chart itself supplies the uniformly bounded
inverse normal speed needed by the crossover correction. -/
theorem speed_inverse_bound (u : X) : (S.speed u)⁻¹ ≤ K := by
  have h := a.line 0 (by simpa using a.positive.le) u
  have e := h.variation 0
  rw [abs_zero,mul_zero] at e
  have he : a.jac u 0 = (S.speed u)⁻¹ :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm e (abs_nonneg _)))
  have b := h.jacobian 0
  rw [he,abs_of_pos (inv_pos.mpr (S.positive u))] at b
  exact b

variable {D : Set (d → ℝ)} {P : Finset (Patch (region D))}

include a in
theorem spatial_difference (A : Partition P) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Smooth (region D)) {R b : ℝ} (hr : 0 < R) (hb : 0 < b) :
    adjustment σ S (loss volume (region D)) (variation volume (region D)) R -
      adjustment σ S (loss volume (region D)) (variation volume (region D)) b =
      leading (LevelCold.normals σ S) (ColdVariance.halfArea A) * log (R/b) -
      (CrossPsi.psi σ S (loss volume (region D)) R -
        CrossPsi.psi σ S (loss volume (region D)) b) := by
  have hn := CrossVariance.normals op bnd smooth A
  have he := CrossDifference.spatial_difference A σ S op bnd smooth hr hb (speed_inverse_bound a)
  rw [leading_eq σ S (ColdVariance.halfArea A)]
  have hwidth : (∫ u, variation volume (region D) (S.normal u) ∂σ) =
      ∫ u, width (ColdVariance.halfArea A) (S.normal u) ∂σ := by
    exact integral_congr_ae (ae_of_all _ fun u => hn (S.normal u))
  rw [hwidth] at he
  exact he

end Lattice.CrossLeading
