module

public import Lattice.UniformVariance
public import Continuum.VarianceArea

/-!
# Geometric area term for the actual variance matrix

The sea uses normalized Haar measure on the unit torus. Translation
vectors are in radians. The first variation sees only a neighbourhood
of zero, whereas the finite part includes every return around the torus.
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
namespace Lattice.VarianceArea

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {S : Set (UnitAddTorus d)}
variable {σ τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure σ] [IsFiniteMeasure τ]

def periodic (S : Set (UnitAddTorus d)) (x : EuclideanSpace ℝ d) :=
  loss volume S (rotate x)

def coefficient (D : Set (d → ℝ)) (S : Set (UnitAddTorus d))
    (σ τ : Measure (Sphere (EuclideanSpace ℝ d))) :=
  Continuum.GeometricExpansion.constant (periodic S) (loss volume (region D)) τ σ

variable [Nonempty d]

theorem existence (m : MeasurableSet S) {K : ℝ} (h : Profile (atoms S) K) :
    ∃ τ : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure τ ∧ Projection (periodic S) τ := by
  let _ : IsFiniteMeasure (atoms S) := Atoms.finite (sea m)
  exact exists_projection (μ := atoms S) (loss_eq m) h

variable (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D) (ne : D.Nonempty)
include cv op ne

theorem averaged (m : MeasurableSet S) {K : ℝ} (h : Profile (atoms S) K)
    (s : Continuum.VarianceArea.Normals (region D) σ) (t : Projection (periodic S) τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      |areaInv d R * Surface.average (filled S) (sites bnd R) -
        (leading τ σ * log R + coefficient D S σ τ)| ≤ C / R^(1/3:ℝ) := by
  let _ : IsFiniteMeasure (atoms S) := Atoms.finite (sea m)
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  obtain ⟨_,k⟩ := Continuum.ConvexSpectrum.profile (Atoms.convex cv) (Atoms.opened op) f (Atoms.nonempty ne)
  have z := (Continuum.VarianceArea.projection_iff (Atoms.convex cv) (Atoms.opened op)
    f (Atoms.nonempty ne)).mpr s
  obtain ⟨C,c,w⟩ := coefficients (μ := atoms S) (loss_eq m) (deficit_eq (Atoms.opened op).measurableSet f)
    h k t z
  refine ⟨C,c,fun R p => ?_⟩
  rw [average_eq op bnd (sea m) (zero_lt_one.trans_le p)]
  exact w R p

theorem uniform (m : MeasurableSet S) {K : ℝ} (h : Profile (atoms S) K)
    (s : Continuum.VarianceArea.Normals (region D) σ) (t : Projection (periodic S) τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ θ ∈ unitCell,
      |areaInv d R * varianceTrace (coeff (filled S)) (sites bnd R θ) -
        (leading τ σ * log R + coefficient D S σ τ)| ≤ C / R^(1/3:ℝ) := by
  obtain ⟨_,c,w⟩ := averaged cv op bnd ne m h s t
  obtain ⟨C,p,q⟩ := UniformVariance.uniform cv op bnd ne (sea m) c w
  refine ⟨C,p,?_⟩
  have e (a : Finset (d → ℤ)) : excess (filled S) a = varianceTrace (coeff (filled S)) a := by
    rw [excess,variance (sea m),zero_variance m]
  simpa only [e] using q

theorem convex {Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ} (h : Interior b Γ r)
    (p : 0 < r) (cg : Convex ℝ Γ) (og : IsOpen Γ) (bg : Bornology.IsBounded Γ) (ng : Γ.Nonempty)
    (s : Continuum.VarianceArea.Normals (region D) σ) (t : Projection (periodic (block b Γ)) τ) :
    0 < leading τ σ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ θ ∈ unitCell,
      |areaInv d R * varianceTrace (coeff (filled (block b Γ))) (sites bnd R θ) -
        (leading τ σ * log R + coefficient D (block b Γ) σ τ)| ≤ C / R^(1/3:ℝ) := by
  have m := Wrapped.measurable b og.measurableSet
  let _ : IsFiniteMeasure (atoms (block b Γ)) := Atoms.finite (sea m)
  have f : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral (Atoms.opened op).measurableSet f
  obtain ⟨_,k⟩ := Momentum.profile h p cg og bg.measure_lt_top ng
  refine ⟨?_,uniform cv op bnd ne m k s t⟩
  obtain ⟨_,x⟩ := UniformVariance.periodic_lower h p og bg ng
  obtain ⟨_,y⟩ := Continuum.PositiveLoss.coercive (Atoms.opened op) (Atoms.bounded bnd) (Atoms.nonempty ne)
  obtain ⟨_,c,w⟩ := averaged cv op bnd ne m k s t
  apply Continuum.FirstMoment.strict (B := coefficient D (block b Γ) σ τ) y x c
  intro R v
  have a := w R v
  rw [average_eq op bnd (sea m) (zero_lt_one.trans_le v)] at a
  exact a

end Lattice.VarianceArea
