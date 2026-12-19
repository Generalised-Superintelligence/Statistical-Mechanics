module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The exponential run comparison

Section 3 of the ground-state proof compares a stationary wall law with
the equal-run laws for an exponential interaction. This file constructs
the bounded solution, integrates the telescoping identity, and characterizes
zero loss on the entire forward wall orbit. The stationary wall law and its
connection to the line energy are inputs from the paper.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset
open scoped MeasureTheory Topology

namespace Dipolar.LineRigidity

/-- The potential whose average increment vanishes at stationarity. -/
def wallPotential (z : ℝ) : ℝ := z - z ^ 2 / 2

/-- The nonnegative part of the line comparison at one wall. -/
def runDefect (a z next : ℝ) : ℝ :=
  (1 - a) / (2 * (1 + a)) * (next - z) ^ 2

/-- The exact comparison for the bounded solution of the run recurrence. -/
theorem run_identity (a z next : ℝ) (denom : 1 + a ≠ 0)
    (recurrence : z = 1 - a * next) :
    1 / (1 + a) - z = runDefect a z next + (wallPotential next - wallPotential z) := by
  unfold runDefect wallPotential
  rw [recurrence]
  field_simp [denom]
  ring

section RecurrenceSolution

variable {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → Ω}

private def runTerm (a : Ω → ℝ) (τ : Ω → Ω) : ℕ → Ω → ℝ
  | 0, _ => 1
  | n + 1, x => -a x * runTerm a τ n (τ x)

/-- An alternating series constructs the bounded solution of the wall
recurrence for measurable coefficients bounded by a common number below one. -/
theorem bounded_recurrence_solution (a : Ω → ℝ) {q : ℝ}
    (τ_meas : Measurable τ) (a_meas : Measurable a)
    (q_nonneg : 0 ≤ q) (q_lt_one : q < 1) (a_bounds : ∀ x, 0 ≤ a x ∧ a x ≤ q) :
    ∃ z : Ω → ℝ, Measurable z ∧
      (∀ x, 0 ≤ z x ∧ z x ≤ 1) ∧ (∀ x, z x = 1 - a x * z (τ x)) := by
  let z : Ω → ℝ := fun x => ∑' n, runTerm a τ n x
  have term_meas (n : ℕ) : Measurable (runTerm a τ n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact a_meas.neg.mul (ih.comp τ_meas)
  have term_bound (n : ℕ) : ∀ x, ‖runTerm a τ n x‖ ≤ q ^ n := by
    induction n with
    | zero => simp [runTerm]
    | succ n ih =>
      intro x
      obtain ⟨lo, hi⟩ := a_bounds x
      rw [runTerm, norm_mul, norm_neg, Real.norm_eq_abs (a x), abs_of_nonneg lo, pow_succ']
      exact mul_le_mul hi (ih (τ x)) (norm_nonneg _) q_nonneg
  have term_sum (x : Ω) : Summable fun n => runTerm a τ n x :=
    (summable_geometric_of_lt_one q_nonneg q_lt_one).of_norm_bounded fun n => term_bound n x
  have converges (x : Ω) :
      Tendsto (fun n => ∑ k ∈ range n, runTerm a τ k x) atTop (𝓝 (z x)) :=
    (term_sum x).hasSum.tendsto_sum_nat
  have z_meas : Measurable z := by
    refine measurable_of_tendsto_metrizable (f := fun n x => ∑ k ∈ range n, runTerm a τ k x)
      (fun n => ?_) (tendsto_pi_nhds.2 converges)
    fun_prop (disch := aesop)
  have sum_step (n : ℕ) (x : Ω) :
      (∑ k ∈ range (n + 1), runTerm a τ k x) =
        1 - a x * (∑ k ∈ range n, runTerm a τ k (τ x)) := by
    rw [sum_range_succ']
    simp only [runTerm, ← mul_sum]
    ring
  have sums_bounded (n : ℕ) :
      ∀ x, 0 ≤ (∑ k ∈ range n, runTerm a τ k x) ∧ (∑ k ∈ range n, runTerm a τ k x) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [sum_step]
      obtain ⟨lo, hi⟩ := ih (τ x)
      have a_nonneg := (a_bounds x).1
      have a_le_one := (a_bounds x).2.trans q_lt_one.le
      have mul_upper := mul_le_mul_of_nonneg_left hi a_nonneg
      have mul_lower := mul_nonneg a_nonneg lo
      exact ⟨by linarith only [mul_upper, a_le_one], by linarith only [mul_lower]⟩
  refine ⟨z, z_meas, fun x => ?_, fun x => ?_⟩
  · exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (converges x)
      (fun n => (sums_bounded n x).1),
      le_of_tendsto_of_tendsto' (converges x) tendsto_const_nhds (fun n => (sums_bounded n x).2)⟩
  · calc
      z x = runTerm a τ 0 x + ∑' n, runTerm a τ (n + 1) x := (term_sum x).tsum_eq_zero_add
      _ = 1 - a x * z (τ x) := by
        simp only [z, runTerm]
        rw [tsum_mul_left, neg_mul, sub_eq_add_neg]

end RecurrenceSolution

private theorem constant_on_fixed_length_orbit (z : ℕ → ℝ) {a : ℝ}
    (a_nonneg : 0 ≤ a) (a_lt_one : a < 1) (bounded : ∀ n, 0 ≤ z n ∧ z n ≤ 1)
    (recurrence : ∀ n, z n = 1 - a * z (n + 1)) :
    z 1 = z 0 := by
  have increment (n : ℕ) :
      z (n + 1) - z n = -a * (z (n + 2) - z (n + 1)) := by
    have rec_next := recurrence (n + 1)
    nlinarith only [recurrence n, rec_next]
  have bound (steps : ℕ) : ∀ n, |z (n + 1) - z n| ≤ a ^ steps := by
    induction steps with
    | zero =>
      intro n
      rw [pow_zero]
      obtain ⟨lo, hi⟩ := bounded n
      obtain ⟨lo_next, hi_next⟩ := bounded (n + 1)
      exact abs_le.2 ⟨by linarith only [hi, lo_next], by linarith only [lo, hi_next]⟩
    | succ steps ih =>
      intro n
      rw [increment n, abs_mul, abs_neg, abs_of_nonneg a_nonneg, pow_succ, mul_comm (a ^ steps)]
      exact mul_le_mul_of_nonneg_left (ih (n + 1)) a_nonneg
  by_contra different
  have abs_pos : 0 < |z 1 - z 0| := abs_pos.2 (sub_ne_zero.mpr different)
  obtain ⟨steps, small⟩ := exists_pow_lt_of_lt_one abs_pos a_lt_one
  exact (not_lt_of_ge (bound steps 0)) small

section WallLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ : Ω → Ω}

private theorem defect_bounds {a z next : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (ht : 0 ≤ next ∧ next ≤ 1) :
    0 ≤ runDefect a z next ∧ runDefect a z next ≤ 1 := by
  have denom : 0 < 2 * (1 + a) := by linarith only [ha.1]
  have coeff_nonneg : 0 ≤ (1 - a) / (2 * (1 + a)) :=
    div_nonneg (sub_nonneg.2 ha.2) denom.le
  have coeff_upper : (1 - a) / (2 * (1 + a)) ≤ 1 := by
    rw [div_le_iff₀ denom]
    linarith only [ha.1]
  have difference_upper : (next - z) ^ 2 ≤ 1 := by
    have low : 0 ≤ 1 + (next - z) := by linarith only [ht.1, hz.2]
    have high : 0 ≤ 1 - (next - z) := by linarith only [ht.2, hz.1]
    nlinarith only [mul_nonneg low high]
  unfold runDefect
  exact ⟨mul_nonneg coeff_nonneg (sq_nonneg _),
    (mul_le_mul coeff_upper difference_upper (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq
      (one_mul _)⟩

private theorem integral_wall_identity [IsFiniteMeasure μ] (pres : MeasurePreserving τ μ μ)
    (a z : Ω → ℝ) (a_meas : Measurable a) (z_meas : Measurable z)
    (a_bounds : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ 1)
    (z_bounds : ∀ᵐ x ∂μ, 0 ≤ z x ∧ z x ≤ 1)
    (recurrence : ∀ᵐ x ∂μ, z x = 1 - a x * z (τ x)) :
    (∫ x, (1 / (1 + a x) - z x) ∂μ) =
      ∫ x, runDefect (a x) (z x) (z (τ x)) ∂μ := by
  have next_bound := pres.quasiMeasurePreserving.ae z_bounds
  have τ_meas : Measurable τ := pres.measurable
  have defect_meas : Measurable (fun x => runDefect (a x) (z x) (z (τ x))) := by
    unfold runDefect
    fun_prop
  have defect_int : Integrable (fun x => runDefect (a x) (z x) (z (τ x))) μ := by
    apply (integrable_const (1 : ℝ)).mono' defect_meas.aestronglyMeasurable
    filter_upwards [a_bounds, z_bounds, next_bound] with x ha hz hn
    obtain ⟨nonneg, le_one⟩ := defect_bounds ha hz hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg nonneg] using le_one
  have pot_meas : Measurable (fun x => wallPotential (z x)) := by
    unfold wallPotential
    fun_prop
  have pot_int : Integrable (fun x => wallPotential (z x)) μ := by
    apply (integrable_const (2 : ℝ)).mono' pot_meas.aestronglyMeasurable
    filter_upwards [z_bounds] with x hx
    rw [Real.norm_eq_abs, abs_le]
    unfold wallPotential
    have p := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
    exact ⟨by nlinarith only [p, hx.1, hx.2], by nlinarith only [hx.2, sq_nonneg (z x)]⟩
  have pot_map : Integrable (fun x => wallPotential (z x)) (Measure.map τ μ) := by
    rw [pres.map_eq]
    exact pot_int
  have pot_shift : Integrable (fun x => wallPotential (z (τ x))) μ :=
    (integrable_map_measure pot_meas.aestronglyMeasurable pres.measurable.aemeasurable).mp pot_map
  have shift_eq : (∫ x, wallPotential (z (τ x)) ∂μ) = ∫ x, wallPotential (z x) ∂μ := by
    rw [← integral_map pres.measurable.aemeasurable pot_map.aestronglyMeasurable, pres.map_eq]
  calc
    (∫ x, (1 / (1 + a x) - z x) ∂μ) =
        ∫ x, (runDefect (a x) (z x) (z (τ x)) +
          (wallPotential (z (τ x)) - wallPotential (z x))) ∂μ := by
      apply integral_congr_ae
      filter_upwards [a_bounds, recurrence] with x ha rec
      exact run_identity _ _ _ (by linarith only [ha.1]) rec
    _ = ∫ x, runDefect (a x) (z x) (z (τ x)) ∂μ := by
      have split := integral_add defect_int (pot_shift.sub pot_int)
      simp only [Pi.sub_apply] at split
      rw [split, integral_sub pot_shift pot_int, shift_eq,
        sub_self, add_zero]

/-- For one exponential kernel, the stationary mean loss is nonnegative.
It is zero exactly when, almost surely, each forward run has the same
length as the first run. The finite measure can be left unnormalized. -/
theorem stationary_exponential_run_comparison [IsFiniteMeasure μ]
    (pres : MeasurePreserving τ μ μ) (length : Ω → ℕ) (z : Ω → ℝ) {ξ : ℝ}
    (ξ_pos : 0 < ξ) (ξ_lt_one : ξ < 1)
    (length_meas : Measurable length) (z_meas : Measurable z)
    (length_pos : ∀ᵐ x ∂μ, 0 < length x)
    (z_bounds : ∀ᵐ x ∂μ, 0 ≤ z x ∧ z x ≤ 1)
    (recurrence : ∀ᵐ x ∂μ, z x = 1 - ξ ^ length x * z (τ x)) :
    let loss := ∫ x, (1 / (1 + ξ ^ length x) - z x) ∂μ
    0 ≤ loss ∧ (loss = 0 ↔ ∀ᵐ x ∂μ, ∀ n : ℕ, length ((τ^[n]) x) = length x) := by
  let a : Ω → ℝ := fun x => ξ ^ length x
  let defect : Ω → ℝ := fun x => runDefect (a x) (z x) (z (τ x))
  have a_meas : Measurable a := (measurable_of_countable (ξ ^ · : ℕ → ℝ)).comp length_meas
  have τ_meas : Measurable τ := pres.measurable
  have a_nonneg (x : Ω) : 0 ≤ a x := pow_nonneg ξ_pos.le _
  have a_bounds : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ 1 :=
    Eventually.of_forall fun x => ⟨a_nonneg x, pow_le_one₀ ξ_pos.le ξ_lt_one.le⟩
  have next_bound := pres.quasiMeasurePreserving.ae z_bounds
  have defect_meas : Measurable defect := by
    dsimp only [defect, runDefect]
    fun_prop
  have defect_bound : ∀ᵐ x ∂μ, 0 ≤ defect x ∧ defect x ≤ 1 := by
    filter_upwards [a_bounds, z_bounds, next_bound] with _ ha hz hn
    exact defect_bounds ha hz hn
  have defect_int : Integrable defect μ := by
    apply (integrable_const (1 : ℝ)).mono' defect_meas.aestronglyMeasurable
    filter_upwards [defect_bound] with x h
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have identity : (∫ x, (1 / (1 + ξ ^ length x) - z x) ∂μ) = ∫ x, defect x ∂μ :=
    integral_wall_identity pres a z a_meas z_meas a_bounds z_bounds recurrence
  dsimp only
  rw [identity]
  have nonnegative : 0 ≤ᵐ[μ] defect := defect_bound.mono fun _ h => h.1
  refine ⟨integral_nonneg_of_ae nonnegative, ?_⟩
  rw [integral_eq_zero_iff_of_nonneg_ae nonnegative defect_int]
  constructor
  · intro zero
    have stable : ∀ᵐ x ∂μ, z (τ x) = z x := by
      filter_upwards [zero, length_pos] with x hzero hlen
      have ha : a x < 1 := pow_lt_one₀ ξ_pos.le ξ_lt_one (Nat.ne_of_gt hlen)
      have coeff : 0 < (1 - a x) / (2 * (1 + a x)) :=
        div_pos (sub_pos.2 ha) (by linarith only [a_nonneg x])
      change runDefect (a x) (z x) (z (τ x)) = 0 at hzero
      unfold runDefect at hzero
      have square_zero := (mul_eq_zero.mp hzero).resolve_left coeff.ne'
      have square_eq := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp square_zero
      exact sub_eq_zero.mp square_eq
    have stable_next := pres.quasiMeasurePreserving.ae stable
    have rec_next := pres.quasiMeasurePreserving.ae recurrence
    have adjacent : ∀ᵐ x ∂μ, length (τ x) = length x := by
      filter_upwards [stable, stable_next, recurrence, rec_next, next_bound, length_pos] with
        x hstable hstable_next hrec hrec_next hb hlen
      have strict : ξ ^ length x < 1 := pow_lt_one₀ ξ_pos.le ξ_lt_one (Nat.ne_of_gt hlen)
      have z_pos : 0 < z (τ x) := by
        have q := mul_le_mul_of_nonneg_left hb.2 (pow_nonneg ξ_pos.le (length x))
        nlinarith only [q, strict, hrec, hstable]
      rw [hstable_next] at hrec_next
      have product_zero : (ξ ^ length (τ x) - ξ ^ length x) * z (τ x) = 0 := by
        nlinarith only [hrec, hrec_next, hstable]
      have powers := sub_eq_zero.mp ((mul_eq_zero.mp product_zero).resolve_right z_pos.ne')
      exact pow_right_injective₀ ξ_pos ξ_lt_one.ne powers
    have all_steps : ∀ᵐ x ∂μ, ∀ n : ℕ, length (τ ((τ^[n]) x)) = length ((τ^[n]) x) :=
      ae_all_iff.2 fun n => (pres.iterate n).quasiMeasurePreserving.ae adjacent
    filter_upwards [all_steps] with x hx
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hx n).trans ih
  · intro lengths
    have rec_all : ∀ᵐ x ∂μ, ∀ n : ℕ,
        z ((τ^[n]) x) = 1 - ξ ^ length ((τ^[n]) x) * z (τ ((τ^[n]) x)) :=
      ae_all_iff.2 fun n => (pres.iterate n).quasiMeasurePreserving.ae recurrence
    have bounds_all : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 ≤ z ((τ^[n]) x) ∧ z ((τ^[n]) x) ≤ 1 :=
      ae_all_iff.2 fun n => (pres.iterate n).quasiMeasurePreserving.ae z_bounds
    filter_upwards [lengths, rec_all, bounds_all, length_pos] with x hx hr hb hl
    let seq : ℕ → ℝ := fun n => z ((τ^[n]) x)
    have seq_rec (n : ℕ) : seq n = 1 - a x * seq (n + 1) := by
      simpa only [seq, a, Function.iterate_succ_apply', hx n] using hr n
    have stable := constant_on_fixed_length_orbit seq (a_nonneg x)
      (pow_lt_one₀ ξ_pos.le ξ_lt_one (Nat.ne_of_gt hl) : a x < 1) hb seq_rec
    change z (τ x) = z x at stable
    change runDefect (a x) (z x) (z (τ x)) = 0
    simp [runDefect, stable]

/-- The comparison applies to any measurable positive run lengths on a
finite stationary wall space. The bounded recurrence solution is supplied
by the alternating series. Values of the lengths on null sets can be reset
to one for the construction. -/
theorem exponential_run_comparison_exists [IsFiniteMeasure μ]
    (pres : MeasurePreserving τ μ μ) (length : Ω → ℕ) {ξ : ℝ}
    (ξ_pos : 0 < ξ) (ξ_lt_one : ξ < 1)
    (length_meas : Measurable length) (length_pos : ∀ᵐ x ∂μ, 0 < length x) :
    ∃ z : Ω → ℝ, Measurable z ∧ (∀ x, 0 ≤ z x ∧ z x ≤ 1) ∧
      (∀ᵐ x ∂μ, z x = 1 - ξ ^ length x * z (τ x)) ∧
      (let loss := ∫ x, (1 / (1 + ξ ^ length x) - z x) ∂μ
      0 ≤ loss ∧ (loss = 0 ↔ ∀ᵐ x ∂μ, ∀ n : ℕ, length ((τ^[n]) x) = length x)) := by
  let clipped : Ω → ℕ := fun x => max 1 (length x)
  let a : Ω → ℝ := fun x => ξ ^ clipped x
  have clipped_meas : Measurable clipped := measurable_const.max length_meas
  have a_meas : Measurable a := (measurable_of_countable (ξ ^ · : ℕ → ℝ)).comp clipped_meas
  have bounds (x : Ω) : 0 ≤ a x ∧ a x ≤ ξ := by
    refine ⟨pow_nonneg ξ_pos.le _, ?_⟩
    have positive : 0 < clipped x := by
      change 0 < max 1 (length x)
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    rw [show a x = ξ ^ clipped x from rfl, hn, pow_succ']
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ (n := n) ξ_pos.le ξ_lt_one.le) ξ_pos.le
  obtain ⟨z, z_meas, z_bounds, z_rec⟩ :=
    bounded_recurrence_solution a pres.measurable a_meas ξ_pos.le ξ_lt_one bounds
  have recurrence : ∀ᵐ x ∂μ, z x = 1 - ξ ^ length x * z (τ x) := by
    filter_upwards [length_pos] with x hx
    simpa only [a, clipped, max_eq_right (show 1 ≤ length x by omega)] using z_rec x
  exact ⟨z, z_meas, z_bounds, recurrence,
    stationary_exponential_run_comparison pres length z ξ_pos ξ_lt_one length_meas z_meas
      length_pos (Eventually.of_forall z_bounds) recurrence⟩

/-- A positive mixture of exponential interactions has the same zero-loss
criterion. The joint kernel representation is supplied through the family
of bounded recurrence solutions and the integrability of its weighted loss. -/
theorem exponential_mixture_comparison [IsFiniteMeasure μ]
    (pres : MeasurePreserving τ μ μ) (length : Ω → ℕ) (length_meas : Measurable length)
    (length_pos : ∀ᵐ x ∂μ, 0 < length x)
    {T : Type*} [MeasurableSpace T] {ν : Measure T} [NeZero ν]
    (weight ξ : T → ℝ) (z : T → Ω → ℝ)
    (valid : ∀ᵐ t ∂ν, 0 < weight t ∧ 0 < ξ t ∧ ξ t < 1 ∧ Measurable (z t) ∧
      (∀ᵐ x ∂μ, 0 ≤ z t x ∧ z t x ≤ 1) ∧
      (∀ᵐ x ∂μ, z t x = 1 - ξ t ^ length x * z t (τ x)))
    (loss_int : Integrable (fun t =>
      weight t * (∫ x, (1 / (1 + ξ t ^ length x) - z t x) ∂μ)) ν) :
    let loss := ∫ t, weight t * (∫ x, (1 / (1 + ξ t ^ length x) - z t x) ∂μ) ∂ν
    0 ≤ loss ∧ (loss = 0 ↔ ∀ᵐ x ∂μ, ∀ n : ℕ, length ((τ^[n]) x) = length x) := by
  let loss (t : T) := ∫ x, (1 / (1 + ξ t ^ length x) - z t x) ∂μ
  let weighted (t : T) := weight t * loss t
  let equalRuns := ∀ᵐ x ∂μ, ∀ n : ℕ, length ((τ^[n]) x) = length x
  have local_comparison : ∀ᵐ t ∂ν, 0 < weight t ∧ 0 ≤ loss t ∧ (loss t = 0 ↔ equalRuns) := by
    filter_upwards [valid] with t h
    obtain ⟨hweight, hξ, hξ_one, hz, bounded, recurrence⟩ := h
    exact ⟨hweight, stationary_exponential_run_comparison pres length (z t) hξ hξ_one length_meas
      hz length_pos bounded recurrence⟩
  have nonnegative : 0 ≤ᵐ[ν] weighted :=
    local_comparison.mono fun _ h => mul_nonneg h.1.le h.2.1
  change 0 ≤ (∫ t, weighted t ∂ν) ∧ ((∫ t, weighted t ∂ν) = 0 ↔ equalRuns)
  refine ⟨integral_nonneg_of_ae nonnegative, ?_⟩
  rw [integral_eq_zero_iff_of_nonneg_ae nonnegative loss_int]
  constructor
  · intro zero
    obtain ⟨t, hzero, h⟩ := (zero.and local_comparison).exists
    change weight t * loss t = 0 at hzero
    exact h.2.2.mp ((mul_eq_zero.mp hzero).resolve_left h.1.ne')
  · intro same
    filter_upwards [local_comparison] with t h
    change weight t * loss t = 0
    rw [h.2.2.mpr same, mul_zero]

end WallLaw

section Crossings

/-- The exchange at a tie between widths n and n+1. -/
def crossing (interaction : ℕ → ℝ) (n : ℕ) : ℝ :=
  (↑n + 1) * interaction n - ↑n * interaction (n + 1)

/-- The width-dependent part of the line energy, divided by two. -/
def widthEnergy (interaction : ℕ → ℝ) (exchange : ℝ) (n : ℕ) : ℝ :=
  (exchange - interaction n) / (n : ℝ)

theorem crossings_increase (interaction : ℕ → ℝ)
    (concave : ∀ n, interaction n + interaction (n + 2) < 2 * interaction (n + 1)) :
    StrictMono (crossing interaction) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have factor : 0 < (↑n : ℝ) + 1 := by positivity
  have inc := mul_pos factor (sub_pos.2 (concave n))
  simp only [crossing, Nat.cast_succ]
  nlinarith only [inc]

private theorem neighboring_energy (interaction : ℕ → ℝ) (exchange : ℝ) {n : ℕ} (pos : 0 < n) :
    widthEnergy interaction exchange (n + 1) - widthEnergy interaction exchange n =
      (crossing interaction n - exchange) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have width_pos : 0 < (n : ℝ) := by exact_mod_cast pos
  have next_pos : 0 < (n : ℝ) + 1 := by positivity
  simp only [widthEnergy, crossing, Nat.cast_succ]
  field_simp [width_pos.ne', next_pos.ne']
  ring

private theorem bounded_chain (f : ℕ → ℝ) (m n : ℕ) (ordered : m ≤ n)
    (step : ∀ k, m ≤ k → k < n → f k ≤ f (k + 1)) :
    f m ≤ f n := by
  induction n with
  | zero =>
    have same : m = 0 := by omega
    rw [same]
  | succ n ih =>
    by_cases same : m = n + 1
    · rw [same]
    · have previous : m ≤ n := by omega
      exact (ih previous fun k hk hkn => step k hk (by omega)).trans (step n previous (by omega))

/-- On the band between the two consecutive exchanges, a positive width
minimizes the line energy over all positive widths. A second width
can tie only at that adjacent crossing. -/
theorem width_band_minimizers (interaction : ℕ → ℝ) (exchange : ℝ) {h k : ℕ}
    (width_pos : 0 < h) (other_pos : 0 < k)
    (concave : ∀ n, interaction n + interaction (n + 2) < 2 * interaction (n + 1))
    (lower : crossing interaction (h - 1) ≤ exchange)
    (upper : exchange ≤ crossing interaction h) :
    widthEnergy interaction exchange h ≤ widthEnergy interaction exchange k ∧
      (widthEnergy interaction exchange h = widthEnergy interaction exchange k ↔
        k = h ∨
          (k + 1 = h ∧ exchange = crossing interaction k) ∨
          (h + 1 = k ∧ exchange = crossing interaction h)) := by
  let e := widthEnergy interaction exchange
  have ordered := crossings_increase interaction concave
  have denom (n : ℕ) (hn : 0 < n) : 0 < (n : ℝ) * ((n : ℝ) + 1) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    positivity
  have diff (n : ℕ) (hn : 0 < n) : e (n + 1) - e n =
      (crossing interaction n - exchange) / ((n : ℝ) * ((n : ℝ) + 1)) :=
    neighboring_energy interaction exchange hn
  have tie (n : ℕ) (hn : 0 < n) : e (n + 1) = e n ↔ exchange = crossing interaction n := by
    rw [← sub_eq_zero, diff n hn, div_eq_zero_iff]
    simp only [(denom n hn).ne', or_false, sub_eq_zero]
    exact eq_comm
  have down (i j : ℕ) (pi : 0 < i) (ordered_ij : i ≤ j) (before : j ≤ h) : e j ≤ e i := by
    have rev : -(e i) ≤ -(e j) := bounded_chain (fun n => -(e n)) i j ordered_ij fun n hn last => by
      have hn_pos : 0 < n := by omega
      have side := (ordered.monotone (show n ≤ h - 1 by omega)).trans lower
      have neg := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 side) (denom n hn_pos).le
      rw [← diff n hn_pos] at neg
      linarith only [neg]
    linarith only [rev]
  have up (i j : ℕ) (after : h ≤ i) (ordered_ij : i ≤ j) : e i ≤ e j :=
    bounded_chain e i j ordered_ij fun n hn _ => by
      have hn_pos : 0 < n := by omega
      have side := upper.trans (ordered.monotone (show h ≤ n by omega))
      have nonneg := div_nonneg (sub_nonneg.2 side) (denom n hn_pos).le
      rwa [← diff n hn_pos, sub_nonneg] at nonneg
  change e h ≤ e k ∧ (e h = e k ↔ _)
  by_cases left : k < h
  · refine ⟨down k h other_pos left.le le_rfl, ?_⟩
    by_cases adjacent : k + 1 = h
    · simpa only [adjacent, show k ≠ h by omega, show h + 1 ≠ k by omega,
        false_or, true_and, false_and, or_false] using tie k other_pos
    · have side := (ordered (show k < h - 1 by omega)).trans_le lower
      have neg := div_neg_of_neg_of_pos (sub_neg.2 side) (denom k other_pos)
      rw [← diff k other_pos, sub_neg] at neg
      have strict := (down (k + 1) h (by omega) (by omega) le_rfl).trans_lt neg
      simp only [strict.ne, show k ≠ h by omega, adjacent, show h + 1 ≠ k by omega, false_and, or_self]
  · by_cases same : k = h
    · subst k
      simp
    · have right : h < k := by omega
      refine ⟨up h k le_rfl right.le, ?_⟩
      by_cases adjacent : h + 1 = k
      · simpa only [adjacent, eq_comm (a := e k) (b := e h), same, show k + 1 ≠ h by omega,
          false_or, true_and, false_and] using tie h width_pos
      · have side := upper.trans_lt (ordered (show h < h + 1 by omega))
        have pos : 0 < h + 1 := by omega
        have positive := div_pos (sub_pos.2 side) (denom (h + 1) pos)
        rw [← diff (h + 1) pos, sub_pos] at positive
        have strict := ((up h (h + 1) le_rfl (by omega)).trans_lt positive).trans_le
          (up (h + 1 + 1) k (by omega) (by omega))
        simp only [strict.ne, same, adjacent, show k + 1 ≠ h by omega, false_and, or_self]

/-- Strict growth of the interaction sum places the selected finite width
strictly below the constant-line energy throughout its band. -/
theorem width_beats_constant (interaction : ℕ → ℝ) (exchange : ℝ) {h : ℕ}
    (width_pos : 0 < h) (grows : interaction h < interaction (h + 1))
    (upper : exchange ≤ crossing interaction h) :
    widthEnergy interaction exchange h < 0 := by
  have h_pos : 0 < (h : ℝ) := by exact_mod_cast width_pos
  have sign := mul_pos h_pos (sub_pos.2 grows)
  have below_crossing : crossing interaction h < interaction h := by
    unfold crossing
    nlinarith only [sign]
  exact div_neg_of_neg_of_pos (sub_neg.2 (upper.trans_lt below_crossing)) h_pos

/-- Unbounded crossings select a finite positive width at every exchange
above crossing zero. The selected width also beats the constant line. -/
theorem unbounded_crossing_phase (interaction : ℕ → ℝ) (exchange : ℝ)
    (concave : ∀ n, interaction n + interaction (n + 2) < 2 * interaction (n + 1))
    (growth : ∀ n, interaction n < interaction (n + 1))
    (unbounded : ∀ j : ℝ, ∃ n, j ≤ crossing interaction n)
    (starts : crossing interaction 0 ≤ exchange) :
    ∃ h, 0 < h ∧ crossing interaction (h - 1) ≤ exchange ∧ exchange ≤ crossing interaction h ∧
      (∀ k, 0 < k → widthEnergy interaction exchange h ≤ widthEnergy interaction exchange k) ∧
      widthEnergy interaction exchange h < 0 := by
  suffices band : ∃ h, 0 < h ∧
      crossing interaction (h - 1) ≤ exchange ∧ exchange ≤ crossing interaction h by
    obtain ⟨h, pos, lower, upper⟩ := band
    exact ⟨h, pos, lower, upper,
      fun _ k_pos => (width_band_minimizers interaction exchange pos k_pos concave lower upper).1,
      width_beats_constant interaction exchange pos (growth h) upper⟩
  by_cases first : exchange = crossing interaction 0
  · exact ⟨1, by decide, starts, first.le.trans
      ((crossings_increase interaction concave) (show 0 < 1 by decide)).le⟩
  · have threshold := unbounded exchange
    have above_start : crossing interaction 0 < exchange := starts.lt_of_ne (Ne.symm first)
    have positive : 0 < Nat.find threshold := by
      by_contra hn
      have hz : Nat.find threshold = 0 := by omega
      have at_zero : exchange ≤ crossing interaction 0 := hz ▸ Nat.find_spec threshold
      exact (not_lt_of_ge at_zero) above_start
    exact ⟨Nat.find threshold, positive,
      (lt_of_not_ge (Nat.find_min threshold (show Nat.find threshold - 1 < Nat.find threshold by omega))).le,
      Nat.find_spec threshold⟩

end Crossings

end Dipolar.LineRigidity

#print axioms Dipolar.LineRigidity.run_identity
#print axioms Dipolar.LineRigidity.bounded_recurrence_solution
#print axioms Dipolar.LineRigidity.stationary_exponential_run_comparison
#print axioms Dipolar.LineRigidity.exponential_run_comparison_exists
#print axioms Dipolar.LineRigidity.exponential_mixture_comparison
#print axioms Dipolar.LineRigidity.crossings_increase
#print axioms Dipolar.LineRigidity.width_band_minimizers
#print axioms Dipolar.LineRigidity.width_beats_constant
#print axioms Dipolar.LineRigidity.unbounded_crossing_phase
