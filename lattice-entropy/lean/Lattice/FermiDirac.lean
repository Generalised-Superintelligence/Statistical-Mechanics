module

public import Lattice.ThresholdVariance
public import Continuum.LogisticWindow

/-!
# Uniform crossover for a Fermi--Dirac occupation

The energy is measured relative to the chemical potential. Take a
level-coordinate chart with the angular Haar measure on the torus and
surface measure divided by twice the volume of the period cell.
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
open Lattice.LocalIncrement Continuum.ThresholdBand Continuum.ThresholdSpectrum
open Continuum.LogisticLaw
namespace Lattice.FermiDirac

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)}
  {g : UnitAddTorus d → ℝ} {K T R r : ℝ}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure τ]

def fermi (g : UnitAddTorus d → ℝ) (T : ℝ) (k : UnitAddTorus d) := (1+exp (g k/T))⁻¹

variable (a : Chart volume σ S g (ThresholdVariance.shift g) K r)
  (k : 2 ≤ K)

omit [Fintype d] in
theorem identification (p : 0 < T) (g : UnitAddTorus d → ℝ) :
    ThresholdVariance.occupation law g T = fermi g T :=
  funext (fun _ => Continuum.LogisticLaw.value p _)

omit [IsFiniteMeasure σ] in
theorem ray (S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)) (p : 0 < T)
    (y : EuclideanSpace ℝ d) (x : X) :
    normal law T S y x =
      Continuum.RayFormula.gap (fun t => weight (rate S T x*t)) ⟪S.normal x,y⟫ := by
  unfold normal Continuum.RayFormula.gap
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t ht
  have u := S.positive x
  rw [Continuum.LogisticWindow.multiplier (show T/S.speed x*t ≠ 0 by positivity),rate]
  ring_nf

include a

omit [IsFiniteMeasure σ] in
theorem admissible (p : 0 < T) : Occupation (fermi g T) := by
  rw [← identification p]
  exact ThresholdVariance.admissible a law T

include k

theorem local_estimate (p : 0 < T) : Local σ S (fermi g T) T (Continuum.ThresholdBand.cost a) r := by
  intro y l
  rw [← identification p,localModel,← funext (ray S p y)]
  exact local_bound a (Continuum.LogisticLaw.regular k) p l

variable [Nonempty d] (cv : Convex ℝ D) (op : IsOpen D)
  (bnd : Bornology.IsBounded D) (ne : D.Nonempty)
  (h : Continuum.VarianceArea.Normals (region D) τ)

include cv op bnd ne h

theorem crossover :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ T : ℝ, 0 < T → ∀ θ ∈ unitCell,
      |areaInv d R * excess (fermi g T) (sites bnd R θ) -
        WarmVariance.expression σ S D τ (fermi g T) T R| ≤ C / R^(1/3:ℝ) := by
  obtain ⟨C,c,u⟩ := WarmVariance.crossover σ S cv op bnd ne h
    (Continuum.ThresholdBand.cost a) a.positive
  refine ⟨C,c,?_⟩
  filter_upwards [u] with R e
  exact fun T p => e T p _ (admissible a p) (local_estimate a k p)

end Lattice.FermiDirac
