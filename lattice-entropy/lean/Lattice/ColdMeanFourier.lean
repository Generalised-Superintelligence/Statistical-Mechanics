module

public import Lattice.ColdMeanFourierSeries

/-! Exact convolution for powers of an occupation with absolutely
summable Fourier coefficients. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology UnitAddTorus
open scoped Classical BigOperators
open Lattice.Symbol
namespace Lattice.ColdMean

variable {d : Type*} [Fintype d] {a b : UnitAddTorus d → ℝ}

theorem coeff_mul (ha : Occupation a) (hb : Occupation b)
    (hc : Summable (fun h => ‖coeff a h‖)) (h : d → ℤ) :
    coeff (fun t => a t * b t) h = ∑' g, coeff a g * coeff b (h-g) := by
  let F (g : d → ℤ) (t : UnitAddTorus d) : ℂ :=
    coeff a g * (mFourier (g-h) t * (b t:ℂ))
  have bd (g : d → ℤ) (t : UnitAddTorus d) : ‖F g t‖ ≤ ‖coeff a g‖ := by
    dsimp only [F]
    rw [norm_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by calc
        _ ≤ 1*1 := mul_le_mul (fourier_norm_point _ _) (occupation_norm hb _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _)
  have hi (g : d → ℤ) : Integrable (F g) := by
    apply (integrable_const ‖coeff a g‖).mono'
    · exact (measurable_const.mul ((mFourier (g-h)).continuous.measurable.mul hb.meas.complex_ofReal)).aestronglyMeasurable
    · exact ae_of_all _ (bd g)
  have hs : Summable (fun g => ∫ t, ‖F g t‖) := by
    apply hc.of_nonneg_of_le
    · exact fun g => integral_nonneg (fun _ => norm_nonneg _)
    · intro g
      have e := integral_mono (hi g).norm (integrable_const ‖coeff a g‖) (bd g)
      simpa using e
  calc
    _ = ∫ t, ∑' g, F g t := by
      unfold coeff mFourierCoeff
      apply integral_congr_ae
      filter_upwards [fourier_series_ae ha hc] with t ht
      have e := (ht.mul_right (b t:ℂ)).mul_left (mFourier (-h) t)
      rw [Complex.ofReal_mul,smul_eq_mul,← e.tsum_eq]
      apply tsum_congr
      intro g
      dsimp only [F]
      rw [show g-h = -h+g by abel,mFourier_add]
      ring
    _ = ∑' g, ∫ t, F g t := (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = _ := by
      apply tsum_congr
      intro g
      unfold F coeff mFourierCoeff
      rw [integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change mFourier (g-h) t * (b t:ℂ) = mFourier (-(h-g)) t • (b t:ℂ)
        rw [show -(h-g) = g-h by abel,smul_eq_mul]

theorem coeff_one (h : d → ℤ) :
    coeff (fun _ : UnitAddTorus d => 1) h = if h = 0 then 1 else 0 := by
  have e := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) h 0
  rw [ContinuousMap.inner_toLp] at e
  simp only [← mFourier_neg,mFourier_zero] at e
  simpa only [ContinuousMap.one_apply,one_mul,coeff,mFourierCoeff,Complex.ofReal_one,
    smul_eq_mul,mul_one] using e

omit [Fintype d] in
theorem occupation_pow (ha : Occupation a) (n : ℕ) : Occupation (fun t => a t ^ n) :=
  ⟨ha.meas.pow_const n,fun t => ⟨pow_nonneg (ha.bounds t).1 _,pow_le_one₀ (ha.bounds t).1 (ha.bounds t).2⟩⟩

theorem power_coeff (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖)) (n : ℕ) :
    ColdWalk.power (coeff a) n = coeff (fun t => a t ^ n) := by
  induction n with
  | zero =>
    funext h
    by_cases hh : h = 0 <;> simp [ColdWalk.power_zero,coeff_one,hh]
  | succ n ih =>
    funext h
    rw [ColdWalk.power_succ hc,ih]
    simpa only [pow_succ'] using (coeff_mul ha (occupation_pow ha n) hc h).symm

#print axioms power_coeff

end Lattice.ColdMean
