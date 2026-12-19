module

public import Lattice.BoundarySites
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Real Fourier multipliers on the Brillouin torus

Use one turn as the period in each coordinate and Haar probability
measure. The Fourier coefficient at j − i is the matrix entry (i,j).
For a bounded real occupation the bulk variance is the integral of
a(1−a). For the indicator of a Fermi sea that integral vanishes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Set UnitAddTorus
open scoped ComplexConjugate
open Lattice.Crystal Lattice.Sampling
namespace Lattice.Symbol

scoped instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
scoped instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def coeff (a : UnitAddTorus d → ℝ) : (d → ℤ) → ℂ :=
  mFourierCoeff fun t => (a t : ℂ)

structure Occupation (a : UnitAddTorus d → ℝ) : Prop where
  meas : Measurable a
  bounds : ∀ t, a t ∈ Icc 0 1

def filled (E : Set (UnitAddTorus d)) : UnitAddTorus d → ℝ := E.indicator (fun _ => 1)

omit [Fintype d] in
theorem sea {E : Set (UnitAddTorus d)} (m : MeasurableSet E) : Occupation (filled E) := by
  refine ⟨measurable_const.indicator m,fun t => ?_⟩
  by_cases ht : t ∈ E <;> simp [filled,ht]

theorem hermitian (a : UnitAddTorus d → ℝ) (h : d → ℤ) : coeff a (-h) = star (coeff a h) := by
  unfold coeff mFourierCoeff
  change _ = conj (∫ t, mFourier (-h) t • (a t:ℂ))
  rw [← integral_conj]
  simp only [mFourier_neg,smul_eq_mul,map_mul,Complex.conj_ofReal]

theorem diagonal (a : UnitAddTorus d → ℝ) : (coeff a 0).re = ∫ t, a t := by
  simp only [coeff,mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul]
  rw [integral_complex_ofReal,Complex.ofReal_re]

theorem Occupation.lp (ha : Occupation a) :
    MemLp (fun t => (a t:ℂ)) 2 (volume : Measure (UnitAddTorus d)) := by
  refine MemLp.of_bound ha.meas.complex_ofReal.aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun t => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.bounds t).1]
    exact (ha.bounds t).2

theorem Occupation.integral (ha : Occupation a) : Integrable a := by
  refine (integrable_const (1:ℝ)).mono' ha.meas.aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (ha.bounds t).1]
    exact (ha.bounds t).2

theorem Occupation.square (ha : Occupation a) : Integrable (fun t => a t ^ 2) := by
  refine (integrable_const (1:ℝ)).mono' (ha.meas.pow_const 2).aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (ha.bounds t).1 (ha.bounds t).2

theorem parseval (ha : Occupation a) :
    HasSum (weight (coeff a)) (∫ t, a t ^ 2) := by
  let f := ha.lp.toLp _
  have e : (⇑f) =ᵐ[volume] fun t => (a t:ℂ) := ha.lp.coeFn_toLp
  have c : mFourierCoeff (⇑f) = coeff a := by
    funext h
    apply integral_congr_ae
    filter_upwards [e] with t ht
    rw [ht]
  have i : (∫ t, ‖f t‖ ^ 2) = ∫ t, a t ^ 2 := by
    apply integral_congr_ae
    filter_upwards [e] with t ht
    rw [ht,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h := hasSum_sq_mFourierCoeff f
  rw [c,i] at h
  exact h.congr_fun fun i => Complex.normSq_eq_norm_sq (coeff a i)

theorem projection {E : Set (UnitAddTorus d)} (m : MeasurableSet E) :
    HasSum (weight (coeff (filled E))) (coeff (filled E) 0).re := by
  have e : (fun t => filled E t ^ 2) = filled E := by
    funext t
    by_cases ht : t ∈ E <;> simp [filled,ht]
  rw [diagonal]
  have h := parseval (sea m)
  rw [e] at h
  exact h

def bulk (a : UnitAddTorus d → ℝ) := ∫ t, a t * (1 - a t)

theorem variance (ha : Occupation a) (A : Finset (d → ℤ)) :
    varianceTrace (coeff a) A - A.card * bulk a =
      ∑' h, weight (coeff a) h * (crossings A h:ℝ) := by
  have h := varianceTrace_sub_bulk_eq_crossings (coeff a) A (hermitian a) (parseval ha).summable
  have e : bulk a = (coeff a 0).re - ∑' h, weight (coeff a) h := by
    rw [diagonal,(parseval ha).tsum_eq,← integral_sub ha.integral ha.square]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by ring
  rw [e]
  exact h

theorem zero_variance {E : Set (UnitAddTorus d)} (m : MeasurableSet E) (A : Finset (d → ℤ)) :
    varianceTrace (coeff (filled E)) A =
      ∑' h, weight (coeff (filled E)) h * (crossings A h:ℝ) :=
  varianceTrace_eq_crossings _ _ (hermitian _) (projection m).summable (projection m).tsum_eq

end Lattice.Symbol
