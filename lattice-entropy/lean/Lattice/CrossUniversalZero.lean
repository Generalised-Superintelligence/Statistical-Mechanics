module

public import Lattice.CrossUniversal

/-!
# The zero-temperature endpoint of the crossover
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real UnitAddTorus
open scoped Classical Lattice.Symbol RealInnerProductSpace
open Continuum.Directions Continuum.SinhWindow
open Continuum.Dilation Continuum.Cosine Continuum.SpectralBody
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GeometricExpansion Continuum.ThresholdBand
open Lattice.Atoms Lattice.Surface Lattice.Symbol Lattice.ColdVariance
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
namespace Lattice.CrossUniversal

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}
  {P : Finset (Patch (region D))}
  {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Surface X (EuclideanSpace ℝ d)) {g : UnitAddTorus d → ℝ} {K r : ℝ}

/-- The cold endpoint follows from the same regular level chart.
Its averaged and mean-absolute errors have the same size exponents. -/
theorem zero_crossover (A : Partition P)
    (op : IsOpen D) (bnd : Bornology.IsBounded D) (smooth : Smooth (region D))
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ L : ℝ, 1 ≤ L →
      |areaInv d L * Surface.average (LevelCooling.cold g) (sites bnd L) -
        coldPrediction σ s A g L| ≤ C/L^(1/3:ℝ) ∧
      (∫ θ in unitCell, |areaInv d L * excess (LevelCooling.cold g) (sites bnd L θ) -
        coldPrediction σ s A g L|) ≤ C/L^(1/4:ℝ) ∧
      ∀ θ ∈ unitCell, |areaInv d L * excess (LevelCooling.cold g) (sites bnd L θ) -
        coldPrediction σ s A g L| ≤ H := by
  obtain ⟨M,model⟩ := ColdVariance.chosen_model A op bnd smooth
  obtain ⟨Cm,cm,mean⟩ := LevelCold.averaged_of_model chart hk op bnd model
  obtain ⟨B,profile⟩ := LevelCold.profile chart hk
  obtain ⟨Ca,ca,absMean⟩ := TubeAbsolute.smooth_geometric_absolute D op bnd smooth
    (halfArea A) (LevelCold.normals σ s) model (LevelCold.seaSet_measurable chart)
    profile (LevelCold.projection chart hk)
  obtain ⟨Hs,hs⟩ := TubeCounting.smooth_bound D op bnd smooth
  let C := Cm+Ca
  let H := max Hs 0 + Cm
  refine ⟨C,H,add_nonneg cm ca,by unfold H; positivity,fun L hl => ?_⟩
  let a := LevelCooling.cold g
  have ha := LevelCooling.cold_admissible chart
  have m : |areaInv d L * Surface.average a (sites bnd L) -
      coldPrediction σ s A g L| ≤ Cm/L^(1/3:ℝ) := mean L hl
  have c0 : C ≥ Cm := by unfold C; linarith
  have c1 : C ≥ Ca := by unfold C; linarith
  refine ⟨m.trans (div_le_div_of_nonneg_right c0 (by positivity)),?_,?_⟩
  · have h := absMean L hl
    have e : ∀ (S : Finset (d → ℤ)), excess a S = Sampling.varianceTrace (coeff a) S := by
      intro S
      simp [a,show LevelCooling.cold g = filled (LevelCold.seaSet g) from rfl,
        excess,Cooling.empty_bulk]
    change (∫ θ in unitCell, |areaInv d L * excess a (sites bnd L θ) -
      coldPrediction σ s A g L|) ≤ _
    simp_rw [e]
    exact h.trans (div_le_div_of_nonneg_right c1 (by positivity))
  · intro θ hθ
    have h := CrossVariance.bounded_shift op bnd (le_max_right Hs 0) hl ha
      (fun z => (hs L hl θ hθ z).trans (le_max_left _ _))
    have eq : areaInv d L*excess a (sites bnd L θ) -
        areaInv d L*Surface.average a (sites bnd L) =
        areaInv d L*(excess a (sites bnd L θ)-Surface.average a (sites bnd L)) := by ring
    rw [← eq] at h
    have p := div_le_self cm (Real.one_le_rpow hl (by positivity : 0 ≤ (1/3:ℝ)))
    exact (abs_sub_le _ (areaInv d L*Surface.average a (sites bnd L)) _).trans
      (add_le_add h (m.trans p))

end Lattice.CrossUniversal
