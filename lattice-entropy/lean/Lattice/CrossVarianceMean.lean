module

public import Lattice.CrossVarianceGeometry

/-!
# Uniform averaged thermal crossover for smooth nonconvex samples
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Classical Pointwise RealInnerProductSpace Lattice.Symbol
open Continuum.Dilation Continuum.Cosine Continuum.Directions Continuum.SpectralBody
open Continuum.FirstVariation Continuum.ScaleSpectrum
open Continuum.ReferenceMoment Continuum.ThermalPair
open Continuum.ThermalRays Continuum.ThermalKernel Continuum.SinhWindow
open Lattice.Atoms Lattice.Surface Lattice.Symbol Lattice.Rescale Lattice.ConvexSample
open Lattice.LocalIncrement
namespace Lattice.CrossVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure τ] {M : ℝ}
  {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d))
  {a : UnitAddTorus d → ℝ} {T R K r : ℝ}

theorem mean_forecast [Nonempty d] (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (model : Models (angular (region D)) τ M) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ a : UnitAddTorus d → ℝ, Occupation a →
      ∀ (ρ : Measure (EuclideanSpace ℝ d)) [IsFiniteMeasure ρ],
        Template (spectrum a) ρ K →
      |areaInv d R * Surface.average a (sites bnd R) -
        forecast (spectrum a) ρ (angular (region D)) τ R| ≤ C/R^(1/3:ℝ) := by
  have f : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  obtain ⟨_,q⟩ := Continuum.PositiveLoss.coercive (Atoms.opened op)
    (Atoms.bounded bnd) (Atoms.nonempty ne)
  obtain ⟨C,c,u⟩ := Continuum.ThermalPair.uniform (3*K) model
  refine ⟨C,c,fun R p a ha ρ _ y => ?_⟩
  let _ := Atoms.finite ha
  rw [average_eq op bnd ha (zero_lt_one.trans_le p)]
  exact u _ _ (Continuum.ReferenceMoment.valid y model q) R p

theorem forecast_expression (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (model : Models (angular (region D)) τ M)
    (ha : Occupation a) (ht : 0 < T) (hR : 0 < R) (hr : 0 < r)
    (h : Local σ s a T K r) :
    forecast (spectrum a) (rays σ (data s ht)) (angular (region D)) τ R =
      WarmVariance.expression σ s D τ a T R := by
  let _ := Atoms.finite ha
  have f : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  obtain ⟨_,q⟩ := Continuum.PositiveLoss.coercive (Atoms.opened op)
    (Atoms.bounded bnd) (Atoms.nonempty ne)
  have w := normals_of_model op bnd model
  have i := inherit_moment (template σ s ha ht hr h) model q
  rw [forecast,Continuum.ThermalKernel.correction σ s model ht hR]
  unfold WarmVariance.expression
  rw [← Continuum.BoundaryMoment.identity i τ,funext (LocalIncrement.identity ha),
    funext (deficit_eq (Atoms.opened op).measurableSet f),← funext w]

theorem averaged [Nonempty d] (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (model : Models (angular (region D)) τ M)
    (K : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ T : ℝ, 0 < T →
      ∀ a : UnitAddTorus d → ℝ, Occupation a → Local σ s a T K r →
      |areaInv d R * Surface.average a (sites bnd R) -
        WarmVariance.expression σ s D τ a T R| ≤ C/R^(1/3:ℝ) := by
  obtain ⟨C,c,u⟩ := mean_forecast op bnd ne model (allowance σ K r)
  refine ⟨C,c,fun R p T ht a ha h => ?_⟩
  rw [← forecast_expression σ s op bnd ne model ha ht (zero_lt_one.trans_le p) hr h]
  exact u R p a ha _ (template σ s ha ht hr h)

end Lattice.CrossVariance
