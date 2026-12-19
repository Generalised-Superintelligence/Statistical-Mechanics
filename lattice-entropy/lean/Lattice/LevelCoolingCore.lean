module

public import Lattice.FermiDirac
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section

open MeasureTheory Set Real UnitAddTorus
open scoped Classical Lattice.Symbol Lattice.Angular
open Continuum.ThresholdBand
namespace Lattice.LevelCooling

variable {d : Type*} [Fintype d]
  {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]
  {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)}
  {g : UnitAddTorus d → ℝ} {K r : ℝ}

variable (a : Chart volume σ S g (ThresholdVariance.shift g) K r)

def constant : ℝ := 2*K*(a.outside.real univ + 2*σ.real univ)

omit [IsFiniteMeasure σ] in
theorem constant_nonneg (hK : 2 ≤ K) : 0 ≤ constant a := by
  unfold constant
  positivity

/-- The chart bounds any integrable nonnegative test of the level by its
one-dimensional integral and its uniform bound on the exterior. -/
theorem test_bound (hK : 2 ≤ K) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hr : ∀ s, ψ s ∈ Icc (0:ℝ) 1) (hi : Integrable ψ)
    {B : ℝ} (hb : ∀ᵐ z ∂a.outside, ψ (g z) ≤ B) :
    (∫ z, ψ (g z)) / 2 ≤ B * a.outside.real univ +
      K * (∫ s, ψ s) * σ.real univ := by
  let := a.compact
  have hk : 0 ≤ K := by linarith
  obtain ⟨hV,hV'⟩ := a.volume (ψ ∘ g) (hψ.comp a.regular) (fun z => hr (g z))
  have outside_le : (∫ z, ψ (g z) ∂a.outside) ≤ B * a.outside.real univ := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (hb.mono fun z hz => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hr _).1]
      exact hz)
  have inner_bound (x : X) (s : ℝ) :
      ‖a.jac x s * ψ (g (a.point x s))‖ ≤ K * ψ s := by
    have hj := (a.line 0 (by simpa using a.positive.le) x).jacobian s
    by_cases hz : a.jac x s = 0
    · simp [hz, mul_nonneg hk (hr s).1]
    · rw [a.level x s hz,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hr s).1]
      exact mul_le_mul_of_nonneg_right hj (hr s).1
  have inner_integrable (x : X) :
      Integrable (fun s => a.jac x s * ψ (g (a.point x s))) := by
    exact (hi.const_mul K).mono'
      ((a.measurable x).mul (hψ.comp (a.regular.comp (a.coordinate x)))).aestronglyMeasurable
      (ae_of_all _ (inner_bound x))
  have inner_le (x : X) : (∫ s, a.jac x s * ψ (g (a.point x s))) ≤ K * ∫ s, ψ s := by
    calc
      _ ≤ ‖∫ s, a.jac x s * ψ (g (a.point x s))‖ := le_abs_self _
      _ ≤ ∫ s, ‖a.jac x s * ψ (g (a.point x s))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s, K * ψ s := integral_mono (inner_integrable x).norm (hi.const_mul K) (inner_bound x)
      _ = _ := integral_const_mul _ _
  have inside_le :
      (∫ x, ∫ s, a.jac x s * ψ (g (a.point x s)) ∂volume ∂σ) ≤
        K * (∫ s, ψ s) * σ.real univ := by
    have h := integral_mono hV (integrable_const (K * ∫ s, ψ s)) inner_le
    simpa only [Function.comp_apply,integral_const, smul_eq_mul, mul_comm (σ.real univ)] using h
  rw [show (∫ z, ψ (g z))/2 =
    (∫ z, ψ (g z) ∂a.outside) + ∫ x, ∫ s, a.jac x s * ψ (g (a.point x s)) ∂volume ∂σ from hV']
  exact add_le_add outside_le inside_le

omit [IsFiniteMeasure σ] in
theorem outside_level (hK : 2 ≤ K) :
    ∀ᵐ z ∂a.outside, 1 ≤ K*|g z| := by
  filter_upwards [a.away 0 (by simpa using a.positive.le)] with z hz
  exact hz.2.1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))

include a in
omit [IsFiniteMeasure σ] in
theorem level_measurable (t : ℝ) : MeasurableSet {z : UnitAddTorus d | |g z| ≤ t} :=
  measurableSet_le (continuous_abs.measurable.comp a.regular) measurable_const

theorem level_volume (hK : 2 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    volume.real {z : UnitAddTorus d | |g z| ≤ t} ≤ constant a * t := by
  let ψ : ℝ → ℝ := (Icc (-t) t).indicator (fun _ => 1)
  have hm : Measurable ψ := measurable_const.indicator measurableSet_Icc
  have hr (s : ℝ) : ψ s ∈ Icc (0:ℝ) 1 := by
    by_cases h : s ∈ Icc (-t) t <;> simp [ψ,h]
  have hi : Integrable ψ :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hb : ∀ᵐ z ∂a.outside, ψ (g z) ≤ K*t := by
    filter_upwards [outside_level a hK] with z hz
    by_cases h : g z ∈ Icc (-t) t
    · simp only [ψ,indicator_of_mem h]
      exact hz.trans (mul_le_mul_of_nonneg_left (abs_le.mpr h) (by linarith))
    · simp [ψ,h,mul_nonneg (by linarith : 0 ≤ K) ht]
  have h := test_bound a hK hm hr hi hb
  have he : (fun z => ψ (g z)) =
      {z : UnitAddTorus d | |g z| ≤ t}.indicator (fun _ => 1) := by
    funext z
    simp [ψ, Set.indicator_apply,abs_le]
  have hψint : (∫ s, ψ s) = 2*t := by
    change (∫ s, (Icc (-t) t).indicator (1 : ℝ → ℝ) s) = _
    rw [integral_indicator_one measurableSet_Icc,Measure.real,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [he] at h
  change (∫ z, {z : UnitAddTorus d | |g z| ≤ t}.indicator (1 : UnitAddTorus d → ℝ) z)/2 ≤ _ at h
  rw [integral_indicator_one (level_measurable a t),hψint] at h
  unfold constant
  linarith

include a in
theorem zero_level (hK : 2 ≤ K) : volume {z : UnitAddTorus d | g z = 0} = 0 := by
  have h := level_volume a hK (t := 0) le_rfl
  have e : {z : UnitAddTorus d | |g z| ≤ 0} = {z : UnitAddTorus d | g z = 0} := by
    ext z
    change |g z| ≤ 0 ↔ g z = 0
    constructor
    · intro h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    · intro h
      simp [h]
  rw [e,mul_zero] at h
  exact (measureReal_eq_zero_iff (measure_ne_top volume _)).mp (le_antisymm h measureReal_nonneg)

end Lattice.LevelCooling
