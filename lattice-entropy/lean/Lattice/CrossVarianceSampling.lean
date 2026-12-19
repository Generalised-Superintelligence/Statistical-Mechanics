module

public import Lattice.CrossVarianceNegative

/-!
# Mean absolute sampling estimates for arbitrary occupations
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Classical Pointwise RealInnerProductSpace Lattice.Symbol
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Continuum.Dilation Continuum.Cosine Continuum.Directions
open Continuum.ScaleSpectrum Continuum.SpectralBody Continuum.WarmComparison
open Lattice.TubeAbsolute
open Continuum.GraphWindow (Smooth)
namespace Lattice.CrossVariance

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}
  {R : ℝ} {τ : Measure (Sphere (EuclideanSpace ℝ d))} [IsFiniteMeasure τ]
  {M K : ℝ}

theorem unitCell_measurable : MeasurableSet (unitCell : Set (d → ℝ)) :=
  .pi Set.countable_univ fun _ _ => measurableSet_Ico

theorem unitCell_volume : volume (unitCell : Set (d → ℝ)) = 1 := by
  simp [unitCell,volume_pi,Measure.pi_pi]

theorem real_shift_mean (op : IsOpen D) (bnd : Bornology.IsBounded D) (p : 0 < R)
    (ha : Occupation a) :
    IntegrableOn (fun θ => excess a (sites bnd R θ)) unitCell ∧
      (∫ θ in unitCell, excess a (sites bnd R θ)) = Surface.average a (sites bnd R) := by
  have i := ShiftTrace.sites_integrable op bnd p (fun A => excess a A)
  have nn : ∀ᵐ θ ∂volume.restrict unitCell, 0 ≤ excess a (sites bnd R θ) := by
    apply ae_of_all
    intro θ
    rw [excess,variance ha]
    exact tsum_nonneg (fun h => mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _))
  exact ⟨i,integral_eq_lintegral_of_nonneg_ae nn i.aestronglyMeasurable⟩

theorem mean_abs_from_lower (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (p : 1 ≤ R) (ha : Occupation a) {E : ℝ} (Epos : 0 ≤ E)
    (lower : ∀ θ ∈ unitCell, -(areaInv d R * (excess a (sites bnd R θ) -
      Surface.average a (sites bnd R))) ≤ E) :
    (∫ θ in unitCell, |areaInv d R * (excess a (sites bnd R θ) -
      Surface.average a (sites bnd R))|) ≤ 2*E := by
  let μ := (volume : Measure (d → ℝ)).restrict unitCell
  have muOne : μ Set.univ = 1 := by
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,unitCell_volume]
  let _ : IsFiniteMeasure μ := ⟨by rw [muOne]; exact ENNReal.one_lt_top⟩
  let f := fun θ => excess a (sites bnd R θ)
  let q := Surface.average a (sites bnd R)
  let g := fun θ => areaInv d R * (f θ - q)
  obtain ⟨fi,avg⟩ := real_shift_mean op bnd (zero_lt_one.trans_le p) ha
  have gi : Integrable g μ := (fi.sub (integrable_const q)).const_mul _
  have zero : (∫ θ, g θ ∂μ) = 0 := by
    unfold g
    rw [integral_const_mul,integral_sub fi (integrable_const q),integral_const,
      smul_eq_mul,show μ.real univ = 1 by simp [Measure.real,muOne],one_mul]
    change areaInv d R * ((∫ θ in unitCell, f θ)-q) = _
    rw [show (∫ θ in unitCell, f θ) = q from avg,sub_self,mul_zero]
  change (∫ θ, |g θ| ∂μ) ≤ _
  have h : ∀ᵐ θ ∂μ, |g θ| ≤ g θ + 2*E := by
    refine (ae_restrict_mem (unitCell_measurable (d := d))).mono fun θ hθ => ?_
    have z := lower θ hθ
    change -g θ ≤ E at z
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∫ θ, g θ + 2*E ∂μ := integral_mono_ae gi.abs (gi.add (integrable_const _)) h
    _ = _ := by rw [integral_add gi (integrable_const _),zero,integral_const,smul_eq_mul,
      show μ.real univ = 1 by simp [Measure.real,muOne],one_mul,zero_add]

/-- For all occupations with the same spectral envelope, smoothness
gives a power bound on the mean absolute sampling error and a bounded
error at every shift. -/
theorem smooth_absolute_sampling [Nonempty d] (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Smooth (region D)) (model : Models (angular (region D)) τ M)
    (K : ℝ) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ a : UnitAddTorus d → ℝ, Occupation a → Envelope (spectrum a) K →
      (∫ θ in unitCell, |areaInv d R * (excess a (sites bnd R θ) -
        Surface.average a (sites bnd R))|) ≤ C/R^(1/4:ℝ) ∧
        ∀ θ ∈ unitCell, |areaInv d R * (excess a (sites bnd R θ) -
          Surface.average a (sites bnd R))| ≤ H := by
  obtain ⟨B,hB⟩ := Lattice.TubeCounting.smooth_bound D op bnd smooth
  let H := max B 0
  let E := (H+3*M) + (H/tailUnit)*linearCost (EuclideanSpace ℝ d) K
  refine ⟨2*|E|,H,by positivity,le_max_right _ _,fun R p a ha env => ⟨?_,?_⟩⟩
  · refine (mean_abs_from_lower op bnd p ha (E := |E|/R^(1/4:ℝ)) (by positivity) ?_).trans_eq (by ring)
    intro θ ht
    exact (aggregate_negative op bnd model (le_max_right _ _) p ha env
      (fun h => (hB R p θ ht h).trans (le_max_left _ _))).trans
      (div_le_div_of_nonneg_right (le_abs_self E) (by positivity))
  · intro θ ht
    exact bounded_shift op bnd (le_max_right _ _) p ha
      (fun h => (hB R p θ ht h).trans (le_max_left _ _))

end Lattice.CrossVariance
