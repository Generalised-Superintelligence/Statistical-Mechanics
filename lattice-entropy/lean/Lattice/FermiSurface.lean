module

public import Lattice.LocalIncrement

/-!
# Variance crossover at arbitrary ratios of size and thermal length

The input is a local estimate of the mean square increment of the
occupation. The surface measure on the momentum side includes the
factor one half and the angular Haar normalization. Both signs of
the normal coordinate are integrated.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise ComplexConjugate RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation Continuum.Cosine
open Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.CosineLaw
open Lattice.Atoms Lattice.Angular Lattice.Wrapped Lattice.Momentum
open Continuum.Directions Continuum.GeometricExpansion
open Continuum.WarmComparison Continuum.ReferenceMoment Continuum.ThermalPair
open Continuum.ThermalRays Continuum.SinhWindow Continuum.ThermalKernel
open Lattice.LocalIncrement Continuum.FirstVariation
namespace Lattice.FermiSurface

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}
variable {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)) {K T R : ℝ}

def boundary (D : Set (d → ℝ)) (a : UnitAddTorus d → ℝ) :=
  ∫ x, variation volume (region D) x ∂spectrum a

def prediction (D : Set (d → ℝ)) (a : UnitAddTorus d → ℝ) (T R : ℝ) :=
  boundary D a + adjustment σ s (loss volume (region D)) (variation volume (region D)) (R*T)

variable [Nonempty d] (cv : Convex ℝ D) (op : IsOpen D)
  (bnd : Bornology.IsBounded D) (ne : D.Nonempty)
include cv op bnd ne

theorem identify (a : UnitAddTorus d → ℝ) (p : 0 < T) (l : 0 < R) :
    ThermalVariance.prediction D a (rays σ (data s p)) R = prediction σ s D a T R := by
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  obtain ⟨τ,_,w⟩ := Continuum.VarianceArea.existence (Atoms.convex cv) (Atoms.opened op)
    f (Atoms.nonempty ne)
  obtain ⟨_,n⟩ := ThermalVariance.model cv op bnd ne w
  rw [← ThermalVariance.formula op bnd w,forecast,Continuum.ThermalKernel.correction σ s n p l]
  unfold prediction boundary Continuum.MomentLimit.moment
  rw [funext (deficit_eq (Atoms.opened op).measurableSet f),funext w]

theorem uniform (K : ℝ) {r : ℝ} (h : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ T : ℝ, 0 < T →
      ∀ a : UnitAddTorus d → ℝ, Occupation a → Local σ s a T K r →
      ∀ θ ∈ unitCell,
        |areaInv d R * excess a (sites bnd R θ) - prediction σ s D a T R| ≤
          C / R^(1/3:ℝ) := by
  obtain ⟨C,c,q⟩ := ThermalVariance.uniform cv op bnd ne (allowance σ K r)
  refine ⟨C,c,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),q] with R l g
  intro T p a ha b θ ht
  rw [← identify σ s cv op bnd ne a p l]
  exact g a ha _ (template σ s ha p h b) θ ht

end Lattice.FermiSurface
