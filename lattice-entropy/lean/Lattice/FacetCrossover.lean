module

public import Lattice.FacetCrossoverBalance

/-! Explicit variance crossover at every shift of a polyhedral sample. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real UnitAddTorus
open scoped Classical Lattice.Symbol RealInnerProductSpace
open Continuum.Directions Continuum.SinhWindow Continuum.ThermalKernel
open Continuum.Dilation Continuum.Cosine Continuum.SpectralBody Continuum.FirstVariation
open Continuum.GeometricExpansion Continuum.ThresholdBand
open Lattice.Atoms Lattice.Surface Lattice.Symbol
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.CrossPoly (Cover halfArea)
namespace Lattice.FacetCrossover

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}
  {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Surface X (EuclideanSpace ℝ d)) {g : UnitAddTorus d → ℝ} {K r : ℝ}

/-- The cold prediction has a power-law error, uniformly in every
shift of every bounded regular-open flat-boundary spatial window. -/
theorem crossover (A : Cover (region D))
    (op : IsOpen D) (bnd : Bornology.IsBounded D) (ne : D.Nonempty)
    (regular : interior (closure (region D)) = region D)
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) (T0 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ 1, ∀ T > 0, T ≤ T0 →
      |WarmVariance.expression σ s D (halfArea A) (FermiDirac.fermi g T) T L -
        prediction σ s A g L T| ≤ C*T^(1/4:ℝ) ∧
      |areaInv d L * Surface.average (FermiDirac.fermi g T) (sites bnd L) -
        prediction σ s A g L T| ≤ C*(1/L^(1/3:ℝ)+T^(1/4:ℝ)) ∧
      ∀ θ ∈ unitCell, |areaInv d L * excess (FermiDirac.fermi g T) (sites bnd L θ) -
        prediction σ s A g L T| ≤ C*(1/L^(1/5:ℝ)+T^(1/4:ℝ)) := by
  obtain ⟨Ce,ce,E⟩ := expression_bound σ s A op bnd ne regular chart hk T0
  obtain ⟨Cv,Bv,cv,bv,V⟩ := CrossPoly.thermal_variance σ s A op bnd ne regular chart hk
  let C := Ce+Cv+Bv
  have c : 0 ≤ C := by unfold C; positivity
  have eh : Ce ≤ C := by unfold C; linarith
  have vh : Cv ≤ C := by unfold C; linarith
  have bh : Bv ≤ C := by unfold C; linarith
  refine ⟨C,c,fun L hl T ht ht0 => ?_⟩
  let F := FermiDirac.fermi g T
  let P := prediction σ s A g L T
  let Q := WarmVariance.expression σ s D (halfArea A) F T L
  have he : |Q-P| ≤ Ce*T^(1/4:ℝ) := E L hl T ht ht0
  obtain ⟨hmean,hpoint⟩ := V L hl T ht
  have ep : |Q-P| ≤ C*T^(1/4:ℝ) :=
    he.trans (mul_le_mul_of_nonneg_right eh (by positivity))
  have alp (p : ℝ) : 0 ≤ L^p := Real.rpow_nonneg (zero_le_one.trans hl) _
  refine ⟨ep,?_,?_⟩
  · exact (abs_sub_le _ Q _).trans ((add_le_add hmean he).trans (by
      rw [mul_add,← div_eq_mul_one_div]
      exact add_le_add (div_le_div_of_nonneg_right vh (alp _))
        (mul_le_mul_of_nonneg_right eh (by positivity))))
  · intro θ hθ
    refine (abs_sub_le _ Q _).trans ((add_le_add (hpoint θ hθ) he).trans ?_)
    rw [mul_add,← div_eq_mul_one_div]
    exact add_le_add (div_le_div_of_nonneg_right bh (alp _))
      (mul_le_mul_of_nonneg_right eh (by positivity))

theorem zero_crossover (A : Cover (region D))
    (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (regular : interior (closure (region D)) = region D)
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      |areaInv d L * Surface.average (LevelCooling.cold g) (sites bnd L) -
        coldPrediction σ s A g L| ≤ C/L^(1/3:ℝ) ∧
      ∀ θ ∈ unitCell, |areaInv d L * excess (LevelCooling.cold g) (sites bnd L θ) -
        coldPrediction σ s A g L| ≤ C/L^(1/5:ℝ) := by
  obtain ⟨C,B,hC,hB,H⟩ := CrossPoly.cold_variance σ s A op bnd regular chart hk
  refine ⟨C+B,add_nonneg hC hB,fun L hl => ?_⟩
  obtain ⟨hmean,hpoint⟩ := H L hl
  exact ⟨hmean.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)),
    fun θ hθ => (hpoint θ hθ).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity))⟩

end Lattice.FacetCrossover
#print axioms Lattice.FacetCrossover.crossover
#print axioms Lattice.FacetCrossover.zero_crossover
