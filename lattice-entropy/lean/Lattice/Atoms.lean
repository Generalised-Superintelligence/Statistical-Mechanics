module

public import Lattice.ConvexSample
public import Continuum.NumberVariance

/-!
# The lattice spectrum as a finite measure

Put mass equal to the square of each Fourier coefficient at the
corresponding lattice vector. This embeds the shift-averaged variance
in the same pairing as the continuum variance.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise ComplexConjugate RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation Continuum.Cosine
open Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.CosineLaw
namespace Lattice.Atoms

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}

def vec (h : d → ℤ) : EuclideanSpace ℝ d := WithLp.toLp 2 (latticeCast h)

def discrete (a : UnitAddTorus d → ℝ) :=
  Measure.count.withDensity (fun h => ENNReal.ofReal (Sampling.weight (coeff a) h))

def spectrum (a : UnitAddTorus d → ℝ) := (discrete a).map vec

def region (D : Set (d → ℝ)) : Set (EuclideanSpace ℝ d) := WithLp.ofLp ⁻¹' D

theorem finite (ha : Occupation a) : IsFiniteMeasure (spectrum a) := by
  have j : Integrable (Sampling.weight (coeff a)) Measure.count :=
    integrable_count_iff.mpr (parseval ha).summable.norm
  let _ : IsFiniteMeasure (discrete a) := isFiniteMeasure_withDensity_ofReal j.2
  exact Measure.isFiniteMeasure_map _ _

theorem evaluate (ha : Occupation a) {f : EuclideanSpace ℝ d → ℝ} {K : ℝ}
    (c : Continuous f) (b : ∀ x, |f x| ≤ K) :
    (∫ x, f x ∂spectrum a) = ∑' h, Sampling.weight (coeff a) h * f (vec h) := by
  have j : Integrable (fun h => Sampling.weight (coeff a) h * f (vec h)) Measure.count := by
    refine (integrable_count_iff.mpr (parseval ha).summable.norm).mul_bdd (c := K)
      (measurable_of_countable _).aestronglyMeasurable ?_
    exact ae_of_all _ fun h => by rw [Real.norm_eq_abs]; exact b _
  rw [spectrum,integral_map (measurable_of_countable _).aemeasurable c.aestronglyMeasurable,discrete,
    integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _]
  have p (h : d → ℤ) : 0 ≤ Sampling.weight (coeff a) h := Complex.normSq_nonneg _
  simp only [ENNReal.toReal_ofReal (p _),smul_eq_mul,integral_countable j]
  simp [Measure.real]

theorem size (m : MeasurableSet D) : volume (region D) = volume D :=
  (PiLp.volume_preserving_ofLp d).measure_preimage m.nullMeasurableSet

omit [Fintype d] in
theorem opened (op : IsOpen D) : IsOpen (region D) :=
  op.preimage (PiLp.continuous_ofLp 2 (fun _ : d => ℝ))

omit [Fintype d] in
theorem convex (cv : Convex ℝ D) : Convex ℝ (region D) :=
  cv.linear_preimage (WithLp.linearEquiv 2 ℝ _).toLinearMap

omit [Fintype d] in
theorem nonempty (ne : D.Nonempty) : (region D).Nonempty := by
  obtain ⟨x,h⟩ := ne
  exact ⟨WithLp.toLp 2 x,h⟩

theorem losses (m : MeasurableSet D) (v : EuclideanSpace ℝ d) :
    loss volume (region D) v = loss volume D v.ofLp := by
  have j : MeasurableSet (leave D v.ofLp) := m.diff (m.preimage (by fun_prop))
  exact congrArg ENNReal.toReal (size j)

theorem average_eq (op : IsOpen D) (bnd : Bornology.IsBounded D) (ha : Occupation a)
    {R : ℝ} (p : 0 < R) :
    areaInv d R * Surface.average a (sites bnd R) = value (spectrum a) (angular (region D)) R := by
  have m := (opened op).measurableSet
  have fin : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ := spectral m fin
  rw [value,Continuum.DampedPair.pair,evaluate ha
    (f := fun x => deficit (angular (region D)) (R⁻¹ • x)) ((Continuum.Cosine.limit _).comp
    (by fun_prop)) (fun _ => cap _ _),
    shift_sum _ (op.smul₀ p.ne').measurableSet (bnd.smul₀ R).measure_lt_top _
      (sampled bnd R) ha,areaInv,div_mul_eq_mul_div,mul_div_assoc,← tsum_div_const]
  congr 1
  refine tsum_congr fun h => ?_
  rw [mul_div_assoc,normalized_loss D p h,deficit_eq m fin,losses op.measurableSet]
  rfl

theorem bounded (bd : Bornology.IsBounded D) : Bornology.IsBounded (region D) := by
  refine (bd.isCompact_closure.image (PiLp.continuous_toLp 2 (fun _ : d => ℝ))).isBounded.subset ?_
  exact fun x q => ⟨x.ofLp,subset_closure q,rfl⟩

end Lattice.Atoms
