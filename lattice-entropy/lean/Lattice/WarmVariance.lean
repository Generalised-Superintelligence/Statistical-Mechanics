module

public import Lattice.FermiSurface
public import Continuum.BoundaryMoment

/-!
# Thermal variance in terms of the occupation and the two surfaces

The first integral sees all translations on the torus, including
returns. Only the second uses the linearized dispersion. The
spatial measure represents the first variation of volume loss.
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
namespace Lattice.WarmVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}
variable {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)) {K T R : ℝ}
variable {τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure τ]

def expression (D : Set (d → ℝ)) (τ : Measure (Sphere (EuclideanSpace ℝ d)))
    (a : UnitAddTorus d → ℝ) (T R : ℝ) :=
  Continuum.BoundaryMoment.integral τ (increment a) +
    adjustment σ s (loss volume (region D)) (variation volume (region D)) (R*T)

variable (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D) (ne : D.Nonempty)
  (w : Continuum.VarianceArea.Normals (region D) τ)
include cv op bnd ne w

theorem boundary (ha : Occupation a) (p : 0 < T) {r : ℝ} (h : 0 < r)
    (m : Local σ s a T K r) :
    FermiSurface.boundary D a = Continuum.BoundaryMoment.integral τ (increment a) := by
  let _ := Atoms.finite ha
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  obtain ⟨_,n⟩ := ThermalVariance.model cv op bnd ne w
  obtain ⟨_,q⟩ := Continuum.PositiveLoss.coercive (Atoms.opened op)
    (Atoms.bounded bnd) (Atoms.nonempty ne)
  have i := inherit_moment (template σ s ha p h m) n q
  rw [← funext (identity ha),Continuum.BoundaryMoment.identity i τ,
    Continuum.MomentLimit.moment,FermiSurface.boundary,funext w]

variable [Nonempty d]

theorem crossover (K : ℝ) {r : ℝ} (h : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ T : ℝ, 0 < T →
      ∀ a : UnitAddTorus d → ℝ, Occupation a → Local σ s a T K r →
      ∀ θ ∈ unitCell,
        |areaInv d R * excess a (sites bnd R θ) - expression σ s D τ a T R| ≤
          C / R^(1/3:ℝ) := by
  obtain ⟨C,c,q⟩ := FermiSurface.uniform σ s cv op bnd ne K h
  refine ⟨C,c,?_⟩
  filter_upwards [q] with R g
  intro T p a ha b θ ht
  have u := g T p a ha b θ ht
  rw [FermiSurface.prediction,boundary σ s cv op bnd ne w ha p h b] at u
  exact u

end Lattice.WarmVariance
