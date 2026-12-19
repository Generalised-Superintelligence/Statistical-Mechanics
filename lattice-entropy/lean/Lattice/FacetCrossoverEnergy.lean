module

public import Lattice.FacetCrossover
public import Lattice.LevelChart

/-! Crossover for a smooth periodic dispersion with regular Fermi level. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Classical Pointwise ContDiff Lattice.Symbol RealInnerProductSpace
open Lattice.Atoms Lattice.Surface Lattice.Symbol Lattice.Crystal
open Lattice.Rescale Lattice.ConvexSample
open Lattice.LevelChart
open Lattice.CrossPoly (Cover halfArea)
open Lattice.SamplingPoly (FlatBoundary)
namespace Lattice.FacetCrossover

variable {d : Type*} [Fintype d] [Nonempty d] {g : UnitAddTorus d → ℝ}

def coldPredictionFor (a : Coordinates g) {D : Set (d → ℝ)} (A : Cover (region D)) (L : ℝ) : ℝ :=
  coldPrediction a.σ a.S A g L

def predictionFor (a : Coordinates g) {D : Set (d → ℝ)} (A : Cover (region D)) (L T : ℝ) : ℝ :=
  prediction a.σ a.S A g L T

def UniformLaw (a : Coordinates g) {D : Set (d → ℝ)}
    (A : Cover (region D)) (bnd : Bornology.IsBounded D) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ 1,
    |areaInv d L * Surface.average (LevelCooling.cold g) (sites bnd L) -
      coldPredictionFor a A L| ≤ C/L^(1/3:ℝ) ∧
    ∀ θ ∈ unitCell, |areaInv d L * excess (LevelCooling.cold g) (sites bnd L θ) -
      coldPredictionFor a A L| ≤ C/L^(1/5:ℝ)) ∧
  ∀ T0 : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ 1, ∀ T > 0, T ≤ T0 →
    |WarmVariance.expression a.σ a.S D (halfArea A) (FermiDirac.fermi g T) T L -
      predictionFor a A L T| ≤ C*T^(1/4:ℝ) ∧
    |areaInv d L * Surface.average (FermiDirac.fermi g T) (sites bnd L) -
      predictionFor a A L T| ≤ C*(1/L^(1/3:ℝ)+T^(1/4:ℝ)) ∧
    ∀ θ ∈ unitCell, |areaInv d L * excess (FermiDirac.fermi g T) (sites bnd L θ) -
      predictionFor a A L T| ≤ C*(1/L^(1/5:ℝ)+T^(1/4:ℝ))

/-- Smooth dispersion and a regular zero level suffice. The chosen energy
coordinates work for every flat regular-open bounded spatial window, and
its chosen normal-area cover works at all scales and temperatures. -/
theorem regular_dispersion (hf : ContDiff ℝ ∞ (g ∘ Angular.wrap))
    (reg : ∀ x, g (Angular.wrap x) = 0 → fderiv ℝ (g ∘ Angular.wrap) x ≠ 0) :
    ∃ a : Coordinates g, ∀ {D : Set (d → ℝ)}, IsOpen D →
      ∀ bnd : Bornology.IsBounded D, D.Nonempty →
      FlatBoundary (region D) → interior (closure (region D)) = region D →
      ∃ A : Cover (region D), UniformLaw a A bnd := by
  obtain ⟨a⟩ := LevelChart.exists_coordinates hf reg
  refine ⟨a,fun {D} op bnd ne flat regular => ?_⟩
  obtain ⟨A⟩ := CrossPoly.exists_cover flat
  refine ⟨A,?_⟩
  exact ⟨zero_crossover a.σ a.S A op bnd regular a.haarChart a.lower,
    fun T0 => crossover a.σ a.S A op bnd ne regular a.haarChart a.lower T0⟩

/-- Equivalently, the same law holds for a dispersion e with chemical
potential μ that is a regular value of its periodic lift. -/
theorem regular_energy (e : UnitAddTorus d → ℝ) (μ : ℝ)
    (hf : ContDiff ℝ ∞ (e ∘ Angular.wrap))
    (reg : ∀ x, e (Angular.wrap x) = μ → fderiv ℝ (e ∘ Angular.wrap) x ≠ 0) :
    ∃ a : Coordinates (fun z => e z-μ), ∀ {D : Set (d → ℝ)}, IsOpen D →
      ∀ bnd : Bornology.IsBounded D, D.Nonempty →
      FlatBoundary (region D) → interior (closure (region D)) = region D →
      ∃ A : Cover (region D), UniformLaw a A bnd := by
  apply regular_dispersion (g:=fun z => e z-μ) (hf.sub contDiff_const)
  intro x hx
  change e (Angular.wrap x)-μ = 0 at hx
  have e' : e (Angular.wrap x) = μ := sub_eq_zero.mp hx
  have h : DifferentiableAt ℝ (e ∘ Angular.wrap) x := hf.differentiable (by simp) x
  change fderiv ℝ ((e ∘ Angular.wrap) - fun _ => μ) x ≠ 0
  rw [fderiv_sub h (differentiableAt_const μ)]
  have hzero : fderiv ℝ (fun _ : d → ℝ => μ) x = 0 := (hasFDerivAt_const μ x).fderiv
  rw [hzero,sub_zero]
  exact reg x e'

end Lattice.FacetCrossover
#print axioms Lattice.FacetCrossover.regular_dispersion
#print axioms Lattice.FacetCrossover.regular_energy
