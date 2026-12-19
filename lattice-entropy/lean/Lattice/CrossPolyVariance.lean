module

public import Lattice.CrossPolyVarianceSampling
public import Lattice.LevelCold

/-! Uniform all-shift variance formulas for polyhedral spatial windows at positive and zero temperature. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real UnitAddTorus
open scoped Classical Pointwise RealInnerProductSpace Lattice.Symbol
open Lattice.Atoms Lattice.Rescale Lattice.ConvexSample Lattice.Sampling
open Lattice.SamplingPoly Lattice.Surface Lattice.Symbol Lattice.LocalIncrement
open Lattice.Crystal
open Continuum.Directions Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.WarmComparison
open Continuum.ThresholdBand Continuum.GeometricExpansion Continuum.ThermalPair Continuum.ReferenceMoment
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}
  {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Continuum.SinhWindow.Surface X (E d))
  {g : UnitAddTorus d → ℝ} {K r : ℝ}

theorem thermal_variance (A : Cover (region D)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (regular : interior (closure (region D)) = region D)
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ L : ℝ, 1 ≤ L → ∀ T : ℝ, 0 < T →
      |areaInv d L * Surface.average (FermiDirac.fermi g T) (sites bnd L) -
        WarmVariance.expression σ s D (halfArea A) (FermiDirac.fermi g T) T L| ≤ C/L^(1/3:ℝ) ∧
      ∀ θ ∈ unitCell, |areaInv d L * excess (FermiDirac.fermi g T) (sites bnd L θ) -
        WarmVariance.expression σ s D (halfArea A) (FermiDirac.fermi g T) T L| ≤ B/L^(1/5:ℝ) := by
  let := halfArea_finite A (Atoms.opened op) (Atoms.bounded bnd)
  obtain ⟨M,model⟩ := spectral_models A (Atoms.opened op) (Atoms.bounded bnd) regular
  have flat : FlatBoundary (region D) := ⟨A.F,A.unit,fun x hx => A.contains x hx⟩
  let K' := Continuum.ThresholdBand.cost chart
  obtain ⟨C,hC,avg⟩ := Lattice.CrossVariance.averaged σ s op bnd ne model K' chart.positive
  obtain ⟨B,hB,samp⟩ := uniform_sampling op bnd flat regular model (3*allowance σ K' r)
  refine ⟨C,B+C,hC,add_nonneg hB hC,fun L p T ht => ?_⟩
  let a := FermiDirac.fermi g T
  have ha : Occupation a := FermiDirac.admissible chart ht
  have hlocal := FermiDirac.local_estimate chart hk ht
  let := Atoms.finite ha
  have env := measured (template σ s ha ht chart.positive hlocal)
  have me := avg L p T ht a ha hlocal
  refine ⟨me,fun θ hθ => ?_⟩
  have sm := samp L p θ hθ a ha env
  have rate : C/L^(1/3:ℝ) ≤ C/L^(1/5:ℝ) :=
    div_le_div_of_nonneg_left hC (by positivity) (Real.rpow_le_rpow_of_exponent_le p (by norm_num))
  calc
    _ ≤ |areaInv d L*(excess a (sites bnd L θ)-Surface.average a (sites bnd L))| +
        |areaInv d L * Surface.average a (sites bnd L) -
          WarmVariance.expression σ s D (halfArea A) a T L| := by
      have e := abs_sub_le (areaInv d L*excess a (sites bnd L θ))
        (areaInv d L*Surface.average a (sites bnd L)) (WarmVariance.expression σ s D (halfArea A) a T L)
      rwa [← mul_sub] at e
    _ ≤ B/L^(1/5:ℝ)+C/L^(1/5:ℝ) := add_le_add sm (me.trans rate)
    _ = _ := by ring

theorem cold_variance (A : Cover (region D)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (regular : interior (closure (region D)) = region D)
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ L : ℝ, 1 ≤ L →
      |areaInv d L * Surface.average (filled (LevelCold.seaSet g)) (sites bnd L) -
        (leading (LevelCold.normals σ s) (halfArea A)*log L +
          VarianceArea.coefficient D (LevelCold.seaSet g) (halfArea A) (LevelCold.normals σ s))| ≤ C/L^(1/3:ℝ) ∧
      ∀ θ ∈ unitCell, |areaInv d L * excess (filled (LevelCold.seaSet g)) (sites bnd L θ) -
        (leading (LevelCold.normals σ s) (halfArea A)*log L +
          VarianceArea.coefficient D (LevelCold.seaSet g) (halfArea A) (LevelCold.normals σ s))| ≤ B/L^(1/5:ℝ) := by
  let := halfArea_finite A (Atoms.opened op) (Atoms.bounded bnd)
  obtain ⟨M,model⟩ := spectral_models A (Atoms.opened op) (Atoms.bounded bnd) regular
  have flat : FlatBoundary (region D) := ⟨A.F,A.unit,fun x hx => A.contains x hx⟩
  obtain ⟨C,hC,avg⟩ := LevelCold.averaged_of_model chart hk op bnd model
  let a := filled (LevelCold.seaSet g)
  have ha : Occupation a := sea (LevelCold.seaSet_measurable chart)
  obtain ⟨K',prof⟩ := LevelCold.profile chart hk
  have prof' : Profile (spectrum a) K' := prof
  have mass : (spectrum a).real univ ≤ 1 := by
    have e := Atoms.evaluate ha (f:=fun _ => (1:ℝ)) (K:=1) continuous_const (by simp)
    simp only [integral_const,smul_eq_mul,mul_one] at e
    rw [e]
    exact Lattice.CrossVariance.total_weight_le ha
  have env : Envelope (spectrum a) (max K' 1) :=
    ⟨prof'.nonneg.trans (le_max_left _ _),mass.trans (le_max_right _ _),fun y =>
      (Continuum.ScaleSpectrum.bound prof' y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  obtain ⟨B,hB,samp⟩ := uniform_sampling op bnd flat regular model (max K' 1)
  refine ⟨C,B+C,hC,add_nonneg hB hC,fun L p => ?_⟩
  have me := avg L p
  refine ⟨me,fun θ hθ => ?_⟩
  have sm := samp L p θ hθ a ha env
  have rate : C/L^(1/3:ℝ) ≤ C/L^(1/5:ℝ) :=
    div_le_div_of_nonneg_left hC (by positivity) (Real.rpow_le_rpow_of_exponent_le p (by norm_num))
  let P := leading (LevelCold.normals σ s) (halfArea A)*log L +
          VarianceArea.coefficient D (LevelCold.seaSet g) (halfArea A) (LevelCold.normals σ s)
  calc
    _ ≤ |areaInv d L*(excess a (sites bnd L θ)-Surface.average a (sites bnd L))| +
        |areaInv d L*Surface.average a (sites bnd L)-P| := by
      have e := abs_sub_le (areaInv d L*excess a (sites bnd L θ))
        (areaInv d L*Surface.average a (sites bnd L)) P
      rwa [← mul_sub] at e
    _ ≤ B/L^(1/5:ℝ)+C/L^(1/5:ℝ) := add_le_add sm (me.trans rate)
    _ = _ := by ring

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.thermal_variance
#print axioms Lattice.CrossPoly.cold_variance
