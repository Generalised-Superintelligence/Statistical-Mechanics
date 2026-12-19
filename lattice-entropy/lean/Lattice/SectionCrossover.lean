module

public import Lattice.SectionCrossoverSampling
public import Lattice.CrossCriterion

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Real UnitAddTorus
open scoped Classical Pointwise RealInnerProductSpace Lattice.Symbol
open Lattice.Atoms Lattice.Rescale Lattice.ConvexSample Lattice.Sampling
open Lattice.Surface Lattice.Symbol Lattice.LocalIncrement Lattice.Crystal
open Continuum.Directions Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.WarmComparison
open Continuum.ThresholdBand Continuum.GeometricExpansion Continuum.ReferenceMoment
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.ColdVariance (halfArea)
namespace Lattice.SectionCrossover

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}
  {P : Finset (Patch (region D))}
  {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d))
  {g : UnitAddTorus d → ℝ} {K r : ℝ} {N : ℕ}

/-- The positive-temperature expression now holds at every shift, with
the fourth-root size error uniform over all positive temperatures. -/
theorem thermal_variance (A : Partition P) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (smooth : Smooth (region D)) (hN : PatternSection.SectionBound D N)
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ L : ℝ, 1 ≤ L → ∀ T : ℝ, 0 < T →
      |areaInv d L * Surface.average (FermiDirac.fermi g T) (sites bnd L) -
        WarmVariance.expression σ s D (halfArea A) (FermiDirac.fermi g T) T L| ≤ C/L^(1/3:ℝ) ∧
      ∀ θ ∈ unitCell, |areaInv d L * excess (FermiDirac.fermi g T) (sites bnd L θ) -
        WarmVariance.expression σ s D (halfArea A) (FermiDirac.fermi g T) T L| ≤ B/L^(1/4:ℝ) := by
  let K' := Continuum.ThresholdBand.cost chart
  obtain ⟨C,_,_,hC,_,_,avg⟩ := Lattice.CrossVariance.crossover σ s A op bnd ne smooth chart hk
  obtain ⟨B,hB,samp⟩ := uniform_sampling op bnd smooth hN (3*allowance σ K' r)
  refine ⟨C,B+C,hC,add_nonneg hB hC,fun L p T ht => ?_⟩
  let a := FermiDirac.fermi g T
  have ha : Occupation a := FermiDirac.admissible chart ht
  have hlocal := FermiDirac.local_estimate chart hk ht
  let := Atoms.finite ha
  have env := measured (template σ s ha ht chart.positive hlocal)
  have me := (avg L p T ht).1
  refine ⟨me,fun θ hθ => ?_⟩
  have sm := samp L p θ hθ a ha env
  have rate : C/L^(1/3:ℝ) ≤ C/L^(1/4:ℝ) :=
    div_le_div_of_nonneg_left hC (by positivity) (Real.rpow_le_rpow_of_exponent_le p (by norm_num))
  calc
    _ ≤ |areaInv d L*(excess a (sites bnd L θ)-Surface.average a (sites bnd L))| +
        |areaInv d L * Surface.average a (sites bnd L) -
          WarmVariance.expression σ s D (halfArea A) a T L| := by
      have e := abs_sub_le (areaInv d L*excess a (sites bnd L θ))
        (areaInv d L*Surface.average a (sites bnd L)) (WarmVariance.expression σ s D (halfArea A) a T L)
      rwa [← mul_sub] at e
    _ ≤ B/L^(1/4:ℝ)+C/L^(1/4:ℝ) := add_le_add sm (me.trans rate)
    _ = _ := by ring

/-- The same spatial assumptions remove the exceptional-shift remainder
at zero temperature. -/
theorem zero_crossover (A : Partition P) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Smooth (region D)) (hN : PatternSection.SectionBound D N)
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ L : ℝ, 1 ≤ L →
      |areaInv d L * Surface.average (LevelCooling.cold g) (sites bnd L) -
        CrossUniversal.coldPrediction σ s A g L| ≤ C/L^(1/3:ℝ) ∧
      ∀ θ ∈ unitCell, |areaInv d L * excess (LevelCooling.cold g) (sites bnd L θ) -
        CrossUniversal.coldPrediction σ s A g L| ≤ B/L^(1/4:ℝ) := by
  obtain ⟨C,_,hC,_,avg⟩ := CrossUniversal.zero_crossover σ s A op bnd smooth chart hk
  let a := LevelCooling.cold g
  have ha : Occupation a := LevelCooling.cold_admissible chart
  obtain ⟨K',prof⟩ := LevelCold.profile chart hk
  have prof' : Profile (spectrum a) K' := prof
  have mass : (spectrum a).real univ ≤ 1 := LocalIncrement.mass ha
  have env : Envelope (spectrum a) (max K' 1) :=
    ⟨prof'.nonneg.trans (le_max_left _ _),mass.trans (le_max_right _ _),fun y =>
      (Continuum.ScaleSpectrum.bound prof' y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  obtain ⟨B,hB,samp⟩ := uniform_sampling op bnd smooth hN (max K' 1)
  refine ⟨C,B+C,hC,add_nonneg hB hC,fun L p => ?_⟩
  have me := (avg L p).1
  refine ⟨me,fun θ hθ => ?_⟩
  have sm := samp L p θ hθ a ha env
  have rate : C/L^(1/3:ℝ) ≤ C/L^(1/4:ℝ) :=
    div_le_div_of_nonneg_left hC (by positivity) (Real.rpow_le_rpow_of_exponent_le p (by norm_num))
  let P := CrossUniversal.coldPrediction σ s A g L
  calc
    _ ≤ |areaInv d L*(excess a (sites bnd L θ)-Surface.average a (sites bnd L))| +
        |areaInv d L*Surface.average a (sites bnd L)-P| := by
      have e := abs_sub_le (areaInv d L*excess a (sites bnd L θ))
        (areaInv d L*Surface.average a (sites bnd L)) P
      rwa [← mul_sub] at e
    _ ≤ B/L^(1/4:ℝ)+C/L^(1/4:ℝ) := add_le_add sm (me.trans rate)
    _ = _ := by ring

/-- Explicit cold crossover prediction with simultaneous power errors
in size and temperature, valid at every sampling shift. -/
theorem crossover (A : Partition P) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (smooth : Smooth (region D)) (hN : PatternSection.SectionBound D N)
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) (T0 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ T : ℝ, 0 < T → T ≤ T0 → ∀ θ ∈ unitCell,
      |areaInv d L * excess (FermiDirac.fermi g T) (sites bnd L θ) -
        CrossUniversal.prediction σ s A g L T| ≤ C*(1/L^(1/4:ℝ)+T^(1/4:ℝ)) := by
  obtain ⟨_,B,_,hB,sample⟩ := thermal_variance σ s A op bnd ne smooth hN chart hk
  obtain ⟨C,hC,expr⟩ := CrossUniversal.expression_bound σ s A op bnd ne smooth chart hk T0
  refine ⟨B+C,add_nonneg hB hC,fun L p T ht hT0 θ hθ => ?_⟩
  let a := FermiDirac.fermi g T
  let Q := WarmVariance.expression σ s D (halfArea A) a T L
  have e := (sample L p T ht).2 θ hθ
  have he := expr L p T ht hT0
  calc
    _ ≤ |areaInv d L*excess a (sites bnd L θ)-Q| +
        |Q-CrossUniversal.prediction σ s A g L T| := abs_sub_le _ _ _
    _ ≤ B/L^(1/4:ℝ)+C*T^(1/4:ℝ) := add_le_add e he
    _ ≤ (B+C)*(1/L^(1/4:ℝ)+T^(1/4:ℝ)) := by
      rw [mul_add,← div_eq_mul_one_div]
      apply add_le_add
      · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity)
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (by positivity)

/-- Unified statement for nonnegative temperatures, including the cold
endpoint, on an actual chart package. -/
theorem coordinates_crossover (A : Partition P) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (smooth : Smooth (region D)) (hN : PatternSection.SectionBound D N)
    (a : LevelChart.Coordinates g) (T0 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ T : ℝ, 0 ≤ T → T ≤ T0 → ∀ θ ∈ unitCell,
      |areaInv d L * excess (Cooling.occupation g 0 T) (sites bnd L θ) -
        CrossCriterion.prediction A a L T| ≤ C*(1/L^(1/4:ℝ)+T^(1/4:ℝ)) := by
  obtain ⟨B,hB,warm⟩ := crossover a.σ a.S A op bnd ne smooth hN a.haarChart a.lower T0
  obtain ⟨_,C,_,hC,cold⟩ := zero_crossover a.σ a.S A op bnd smooth hN a.haarChart a.lower
  refine ⟨B+C,add_nonneg hB hC,fun L p T ht hT0 θ hθ => ?_⟩
  rcases ht.eq_or_lt with h|h
  · rw [← h,CrossCriterion.zero,CrossCriterion.prediction,ite_eq_left rfl,
      Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),add_zero]
    exact ((cold L p).2 θ hθ).trans (by
      rw [← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hB) (by positivity))
  · rw [CrossCriterion.occupancy h,CrossCriterion.prediction,ite_eq_right h.ne']
    exact (warm L p T h hT0 θ hθ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity))

#print axioms coordinates_crossover

end Lattice.SectionCrossover
