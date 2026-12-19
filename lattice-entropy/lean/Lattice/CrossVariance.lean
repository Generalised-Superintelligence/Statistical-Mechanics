module

public import Lattice.CrossVarianceSampling

/-!
# Smooth-cut Fermi--Dirac variance crossover

The area-normalized error is uniform at all positive temperatures.
The shift average has a one-third power remainder. Mean absolute
sampling error has a one-quarter power remainder, including nonconvex
cuts. Individual shifts have a uniform bounded remainder.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Classical Pointwise RealInnerProductSpace Lattice.Symbol
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Continuum.Dilation Continuum.Cosine Continuum.Directions
open Continuum.ScaleSpectrum Continuum.SpectralBody Continuum.WarmComparison
open Continuum.ReferenceMoment Continuum.ThermalPair Continuum.ThermalRays Continuum.SinhWindow
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.ColdVariance Lattice.LocalIncrement
open Continuum.ThresholdBand
namespace Lattice.CrossVariance

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure τ] {M : ℝ}
  {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ]
  (s : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d))

theorem crossover_model (op : IsOpen D) (bnd : Bornology.IsBounded D) (ne : D.Nonempty)
    (smooth : Smooth (region D)) (model : Models (angular (region D)) τ M)
    (K : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ C B H : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ H ∧
      ∀ R : ℝ, 1 ≤ R → ∀ T : ℝ, 0 < T → ∀ a : UnitAddTorus d → ℝ,
        Occupation a → Local σ s a T K r →
      |areaInv d R * Surface.average a (sites bnd R) - WarmVariance.expression σ s D τ a T R| ≤ C/R^(1/3:ℝ) ∧
      (∫ θ in unitCell, |areaInv d R * excess a (sites bnd R θ) -
        WarmVariance.expression σ s D τ a T R|) ≤ B/R^(1/4:ℝ) ∧
      ∀ θ ∈ unitCell, |areaInv d R * excess a (sites bnd R θ) -
        WarmVariance.expression σ s D τ a T R| ≤ H := by
  obtain ⟨C,c,u⟩ := averaged σ s op bnd ne model K hr
  obtain ⟨B,H,b,h,est⟩ := smooth_absolute_sampling op bnd smooth model (3*allowance σ K r)
  refine ⟨C,B+C,H+C,c,add_nonneg b c,add_nonneg h c,fun R p T ht a ha hl => ?_⟩
  let _ := Atoms.finite ha
  have env := measured (template σ s ha ht hr hl)
  obtain ⟨sample_abs,sample_bound⟩ := est R p a ha env
  have mean := u R p T ht a ha hl
  refine ⟨mean,?_⟩
  let μ := (volume : Measure (d → ℝ)).restrict unitCell
  have muOne : μ Set.univ = 1 := by
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,unitCell_volume]
  let _ : IsFiniteMeasure μ := ⟨by rw [muOne]; exact ENNReal.one_lt_top⟩
  let f := fun θ => excess a (sites bnd R θ)
  let q := Surface.average a (sites bnd R)
  let P := WarmVariance.expression σ s D τ a T R
  let g := fun θ => areaInv d R * (f θ-q)
  let err := fun θ => areaInv d R*f θ-P
  let E := |areaInv d R*q-P|
  obtain ⟨fi,_⟩ := real_shift_mean op bnd (zero_lt_one.trans_le p) ha
  have gi : Integrable g μ := (fi.sub (integrable_const q)).const_mul _
  have ei : Integrable err μ := (fi.const_mul _).sub (integrable_const P)
  have tri : ∀ θ, |err θ| ≤ |g θ| + E := by
    intro θ
    have v : err θ = g θ + (areaInv d R*q-P) := by unfold err g; ring
    rw [v]
    exact abs_add_le _ _
  have hmean : E ≤ C / R^(1/3:ℝ) := mean
  have hrate : C / R^(1/3:ℝ) ≤ C / R^(1/4:ℝ) :=
    div_le_div_of_nonneg_left c (by positivity)
      (Real.rpow_le_rpow_of_exponent_le p (by norm_num))
  constructor
  · change (∫ θ, |err θ| ∂μ) ≤ _
    calc
      _ ≤ ∫ θ, |g θ| + E ∂μ := integral_mono ei.abs (gi.abs.add (integrable_const E)) tri
      _ = (∫ θ, |g θ| ∂μ)+E := by
        rw [integral_add gi.abs (integrable_const _),integral_const,smul_eq_mul,
          show μ.real univ = 1 by simp [Measure.real,muOne],one_mul]
      _ ≤ B/R^(1/4:ℝ)+C/R^(1/4:ℝ) := add_le_add sample_abs (hmean.trans hrate)
      _ = _ := by ring
  · intro θ hθ
    have hb : C/R^(1/3:ℝ) ≤ C := div_le_self c (Real.one_le_rpow p (by positivity))
    exact (tri θ).trans (add_le_add (sample_bound θ hθ) (hmean.trans hb))

variable {S : Finset (Patch (region D))} {g : UnitAddTorus d → ℝ} {K r : ℝ}

/-- Uniform averaged and mean-absolute crossover for smooth bounded open
spatial domains with chosen graph partition, at every positive temperature. -/
theorem crossover (A : Partition S) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (smooth : Smooth (region D))
    (chart : Chart volume σ s g (ThresholdVariance.shift g) K r) (hk : 2 ≤ K) :
    ∃ C B H : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ H ∧
      ∀ R : ℝ, 1 ≤ R → ∀ T : ℝ, 0 < T →
      |areaInv d R * Surface.average (FermiDirac.fermi g T) (sites bnd R) -
        WarmVariance.expression σ s D (halfArea A) (FermiDirac.fermi g T) T R| ≤ C/R^(1/3:ℝ) ∧
      (∫ θ in unitCell, |areaInv d R * excess (FermiDirac.fermi g T) (sites bnd R θ) -
        WarmVariance.expression σ s D (halfArea A) (FermiDirac.fermi g T) T R|) ≤ B/R^(1/4:ℝ) ∧
      ∀ θ ∈ unitCell, |areaInv d R * excess (FermiDirac.fermi g T) (sites bnd R θ) -
        WarmVariance.expression σ s D (halfArea A) (FermiDirac.fermi g T) T R| ≤ H := by
  obtain ⟨M,model⟩ := ColdVariance.chosen_model A op bnd smooth
  obtain ⟨C,B,H,c,b,h,est⟩ := crossover_model σ s op bnd ne smooth model
    (Continuum.ThresholdBand.cost chart) chart.positive
  refine ⟨C,B,H,c,b,h,fun R p T ht => ?_⟩
  exact est R p T ht _ (FermiDirac.admissible chart ht) (FermiDirac.local_estimate chart hk ht)

end Lattice.CrossVariance
