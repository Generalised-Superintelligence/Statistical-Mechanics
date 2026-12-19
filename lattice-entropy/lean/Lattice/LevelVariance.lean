module

public import Lattice.LevelVarianceBoundary

/-!
# Fixed-temperature limit of the thermal variance correction
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Classical RealInnerProductSpace Lattice.Symbol
open Continuum.Dilation Continuum.Cosine Continuum.Directions
open Continuum.SpectralBody Continuum.ThermalRays Continuum.SinhWindow
open Continuum.MomentLimit Continuum.ThermalKernel Continuum.CosineLaw
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.FirstVariation
open Lattice.Atoms
namespace Lattice.LevelVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure τ] {M : ℝ}
  {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)) {T : ℝ}

/-- For fixed positive temperature the ray correction vanishes on
the area scale. The first ray moment is finite, and the restoration
error tends to zero separately with a one-over-size bound. -/
theorem adjustment_limit_of_model (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (model : Models (angular (region D)) τ M) (ht : 0 < T) :
    Tendsto (fun R : ℝ => adjustment σ s (loss volume (region D))
      (variation volume (region D)) (R*T)) atTop (𝓝 0) := by
  let ρ := rays σ (data s ht)
  let _ : IsFiniteMeasure ρ := Continuum.ThermalRays.finite σ (data s ht)
  have f : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  have w := Lattice.CrossVariance.normals_of_model op bnd model
  have first := Continuum.ThermalRays.first σ (data s ht)
  let q := fun R : ℝ => value ρ (angular (region D)) R - moment ρ τ
  let p := fun R : ℝ => Continuum.ThermalPair.correction ρ (angular (region D)) τ R
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa only [q,ρ,sub_self] using (Continuum.MomentLimit.limit model first).sub_const (moment ρ τ)
  have bound : ∀ᶠ R : ℝ in atTop, ‖p R-q R‖ ≤ (M*ρ.real univ)/R := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    rw [Real.norm_eq_abs]
    have h := Continuum.RayReference.restore_error model hR first
    simpa only [p,q,Continuum.ThermalPair.correction,div_mul_eq_mul_div] using h
  have small : Tendsto (fun R : ℝ => ‖p R-q R‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) bound
      (tendsto_const_nhds.div_atTop tendsto_id)
  have hp : Tendsto p atTop (𝓝 0) := by
    have hdiff := tendsto_zero_iff_norm_tendsto_zero.mpr small
    have hsum := hdiff.add hq
    simpa only [sub_add_cancel,zero_add] using hsum
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  change Continuum.ThermalPair.correction (rays σ (data s ht)) (angular (region D)) τ R = _
  rw [Continuum.ThermalKernel.correction σ s model ht hR,
    funext (deficit_eq (Atoms.opened op).measurableSet f),← funext w]

omit [IsFiniteMeasure τ] in
theorem adjustment_limit {S : Finset (Patch (region D))} (A : Partition S)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) (smooth : Smooth (region D)) (ht : 0 < T) :
    Tendsto (fun R : ℝ => adjustment σ s (loss volume (region D))
      (variation volume (region D)) (R*T)) atTop (𝓝 0) := by
  obtain ⟨M,model⟩ := Lattice.ColdVariance.chosen_model A op bnd smooth
  exact adjustment_limit_of_model σ s op bnd model ht

variable {S : Finset (Patch (region D))}

/-- At any fixed positive temperature the exact variance expression
tends to the warm boundary variance coefficient. -/
theorem expression_limit (a : UnitAddTorus d → ℝ) (A : Partition S)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) (smooth : Smooth (region D)) (ht : 0 < T) :
    Tendsto (fun R : ℝ => WarmVariance.expression σ s D (ColdVariance.halfArea A) a T R)
      atTop (𝓝 (WarmBoundary.B a LayerTransfer.variance A)) := by
  rw [B_eq]
  unfold WarmVariance.expression
  simpa only [add_zero] using (adjustment_limit σ s A op bnd smooth ht).const_add
    (Continuum.BoundaryMoment.integral (ColdVariance.halfArea A) (LocalIncrement.increment a))

end Lattice.LevelVariance
