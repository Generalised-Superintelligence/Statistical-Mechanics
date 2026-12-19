module

public import Dipolar.LineRigidity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Width selection for a positive exponential mixture

For a line interaction in the representation of Section 3, only the first
weighted difference needs to be integrable. The total mass of the weight can
be infinite. Strict concavity, sublinear growth and the width rule follow
without assumptions on the decay rate of consecutive differences.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology Dipolar.LineRigidity

namespace Dipolar.WidthKernel

def profile (x : ℝ) (n : ℕ) : ℝ := (1 - x ^ n) / (1 + x ^ n)

theorem profile_shape {x : ℝ} (hx : 0 < x) (lt : x < 1) (n : ℕ) :
    profile x n < profile x (n + 1) ∧
    profile x n + profile x (n + 2) < 2 * profile x (n + 1) := by
  have hu : 0 < x ^ n := by positivity
  have hv : 0 < 1 - x ^ n * x := by
    rw [← pow_succ]
    exact sub_pos.mpr (pow_lt_one₀ hx.le lt (by omega))
  have gap : profile x (n+1) - profile x n =
      2 * x ^ n * (1 - x) / ((1 + x ^ n) * (1 + x ^ n * x)) := by
    simp only [profile, pow_succ]
    field_simp
    ring
  have curve : 2 * profile x (n + 1) - (profile x n + profile x (n + 2)) =
      2 * x ^ n * (1 - x)^2 * (1 - x ^ n * x) /
      ((1 + x ^ n) * (1 + x ^ n * x) * (1 + x ^ n * x * x)) := by
    simp only [profile, pow_succ]
    field_simp
    ring
  have : 0 < 1 - x := sub_pos.mpr lt
  constructor
  · rw [← sub_pos, gap]
    positivity
  · rw [← sub_pos, curve]
    positivity

theorem profile_bounds {x : ℝ} (hx : 0 < x) (lt : x < 1) (n : ℕ) :
    0 ≤ profile x n ∧ profile x n ≤ 1 ∧ profile x n ≤ ↑n * (1 - x) := by
  have hu : 0 < x ^ n := by positivity
  have up : x ^ n ≤ 1 := pow_le_one₀ hx.le lt.le
  have lower : 0 ≤ 1 - x ^ n := sub_nonneg.mpr up
  have b : profile x n ≤ 1 - x ^ n :=
    div_le_self lower (by linarith)
  have geom (k : ℕ) : 1 - x ^ k ≤ ↑k * (1 - x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.le lt.le (n := k)))
        (sub_nonneg.mpr lt.le)]
  exact ⟨div_nonneg lower (by positivity), by linarith, b.trans (geom n)⟩

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

private theorem integral_strict [NeZero μ] {f g : T → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ᵐ t ∂μ, f t < g t) :
    (∫ t, f t ∂μ) < ∫ t, g t ∂μ := by
  have pos : ∀ᵐ t ∂μ, 0 < (g - f) t := h.mono fun _ p => sub_pos.mpr p
  have nn : 0 ≤ᵐ[μ] g - f := pos.mono fun _ p => p.le
  have result : 0 < ∫ t, (g - f) t ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun eq => ?_
    obtain ⟨t, ht, hz⟩ := (pos.and
      ((integral_eq_zero_iff_of_nonneg_ae nn (hg.sub hf)).mp eq.symm)).exists
    exact ht.ne' hz
  rwa [show (∫ t, (g - f) t ∂μ) = (∫ t, g t ∂μ) - ∫ t, f t ∂μ from
    integral_sub hg hf, sub_pos] at result

def widths (μ : Measure T) (w x : T → ℝ) (n : ℕ) :=
  ∫ t, w t * profile (x t) n ∂μ

variable {w x : T → ℝ}

structure Data (μ : Measure T) (w x : T → ℝ) : Prop where
  weight : Measurable w
  ratio : Measurable x
  valid : ∀ᵐ t ∂μ, 0 < w t ∧ 0 < x t ∧ x t < 1
  finite : Integrable (fun t => w t * (1 - x t)) μ

theorem Data.integrable (d : Data μ w x) (n : ℕ) :
    Integrable (fun t => w t * profile (x t) n) μ := by
  refine (d.finite.const_mul (n : ℝ)).mono' ?_ ?_
  · have hw := d.weight
    have hx := d.ratio
    unfold profile
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [d.valid] with t ht
    have b := profile_bounds ht.2.1 ht.2.2 n
    rw [Real.norm_of_nonneg (mul_nonneg ht.1.le b.1)]
    exact (mul_le_mul_of_nonneg_left b.2.2 ht.1.le).trans_eq (by ring)

theorem Data.shape [NeZero μ] (d : Data μ w x) (n : ℕ) :
    widths μ w x n < widths μ w x (n+1) ∧
    widths μ w x n + widths μ w x (n+2) < 2 * widths μ w x (n+1) := by
  unfold widths
  constructor
  · refine integral_strict (d.integrable n) (d.integrable (n+1)) ?_
    filter_upwards [d.valid] with t ht
    exact mul_lt_mul_of_pos_left (profile_shape ht.2.1 ht.2.2 n).1 ht.1
  · rw [← integral_add (d.integrable n) (d.integrable (n+2)), ← integral_const_mul]
    refine integral_strict ((d.integrable n).add (d.integrable (n+2)))
      ((d.integrable (n+1)).const_mul 2) ?_
    filter_upwards [d.valid] with t ht
    linarith only [mul_lt_mul_of_pos_left (profile_shape ht.2.1 ht.2.2 n).2 ht.1]

theorem Data.sublinear (d : Data μ w x) :
    Tendsto (fun n : ℕ => widths μ w x n / n) atTop (𝓝 0) := by
  let f := fun (n : ℕ) (t : T) => w t * profile (x t) n / n
  have bound (n : ℕ) : ∀ᵐ t ∂μ, ‖f n t‖ ≤ w t * (1 - x t) := by
    filter_upwards [d.valid] with t ht
    have b := profile_bounds ht.2.1 ht.2.2 n
    have h0 : 0 ≤ w t * profile (x t) n := mul_nonneg ht.1.le b.1
    unfold f
    rw [Real.norm_of_nonneg (div_nonneg h0 (by positivity))]
    by_cases hn : n = 0
    · rw [hn, Nat.cast_zero, div_zero]
      exact mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.2.le)
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      exact (mul_le_mul_of_nonneg_left b.2.2 ht.1.le).trans_eq (by ring)
  have lim : ∀ᵐ t ∂μ, Tendsto (fun n => f n t) atTop (𝓝 0) := by
    filter_upwards [d.valid] with t ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds (x := w t) |>.div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
    · exact Eventually.of_forall fun n =>
        div_nonneg (mul_nonneg ht.1.le (profile_bounds ht.2.1 ht.2.2 n).1) (by positivity)
    · refine Eventually.of_forall fun n => div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_of_le_one_right ht.1.le (profile_bounds ht.2.1 ht.2.2 n).2.1
  have r := tendsto_integral_of_dominated_convergence (μ := μ) (F := f) (f := fun _ => (0 : ℝ))
    (fun t => w t * (1 - x t)) (fun n => ((d.integrable n).div_const _).aestronglyMeasurable)
    d.finite bound lim
  simpa only [f, integral_div, integral_zero, widths] using r

/-- If some finite width beats the constant line, a crossing at or above
the exchange must exist. Otherwise the energies decrease from a negative
value even though their limit is zero. -/
theorem crossing_exists {D : ℕ → ℝ} {j : ℝ}
    (lim : Tendsto (fun n : ℕ => D n / n) atTop (𝓝 0))
    (beats : ∃ n : ℕ, 0 < n ∧ j < D n) : ∃ n, j ≤ crossing D n := by
  by_contra! small
  obtain ⟨n, pos, low⟩ := beats
  have limit : Tendsto (widthEnergy D j) atTop (𝓝 0) := by
    have z := ((tendsto_const_nhds (x := j)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).sub lim
    change Tendsto (fun n : ℕ => (j - D n) / ↑n) atTop (𝓝 0)
    simpa only [sub_div, sub_zero] using z
  have neg : widthEnergy D j n < 0 := div_neg_of_neg_of_pos (sub_neg.mpr low) (by positivity)
  apply neg.not_ge
  refine le_of_tendsto limit ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have pk : 0 < (k : ℝ) := by exact_mod_cast pos.trans_le hk
    have r := small k
    unfold crossing at r
    simp only [widthEnergy, Nat.cast_succ]
    rw [div_le_div_iff₀ (by positivity) pk]
    linarith only [r]

/-- No large-width estimate on successive increments is necessary. -/
theorem Data.select [NeZero μ] (d : Data μ w x)
    (unbounded : ∀ a : ℝ, ∃ n : ℕ, 0 < n ∧ a < widths μ w x n)
    {j : ℝ} (hj : 0 ≤ j) :
    ∃ h, 0 < h ∧ crossing (widths μ w x) (h - 1) ≤ j ∧ j ≤ crossing (widths μ w x) h ∧
      (∀ k, 0 < k → widthEnergy (widths μ w x) j h ≤ widthEnergy (widths μ w x) j k) ∧
      widthEnergy (widths μ w x) j h < 0 := by
  refine unbounded_crossing_phase _ j (fun n => (d.shape n).2) (fun n => (d.shape n).1)
    (fun a => crossing_exists d.sublinear (unbounded a)) ?_
  simpa [crossing, widths, profile] using hj

/-- The total weight is the accumulation threshold, including infinite mass. -/
theorem Data.threshold (d : Data μ w x) :
    Tendsto (fun n => ENNReal.ofReal (widths μ w x n)) atTop
      (𝓝 (∫⁻ t, ENNReal.ofReal (w t) ∂μ)) := by
  let f := fun (n : ℕ) t => ENNReal.ofReal (w t * profile (x t) n)
  have rewrite_width (n : ℕ) : ENNReal.ofReal (widths μ w x n) = ∫⁻ t, f n t ∂μ := by
    refine ofReal_integral_eq_lintegral_ofReal (d.integrable n) ?_
    filter_upwards [d.valid] with t ht
    exact mul_nonneg ht.1.le (profile_bounds ht.2.1 ht.2.2 n).1
  simp_rw [rewrite_width]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (d.integrable n).aemeasurable.ennreal_ofReal) ?_ ?_
  · filter_upwards [d.valid] with t ht
    exact monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (profile_shape ht.2.1 ht.2.2 n).1.le ht.1.le)
  · filter_upwards [d.valid] with t ht
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one ht.2.1.le ht.2.2
    have one : Tendsto (fun n => profile (x t) n) atTop (𝓝 1) := by
      simpa only [profile, Pi.div_def, sub_zero, add_zero, div_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add hz) (by norm_num)
    apply ENNReal.tendsto_ofReal
    simpa only [mul_one] using (tendsto_const_nhds (x := w t)).mul one

/-- For any nonnegative exchange a finite optimal width strictly improves
on the constant phase exactly below the total mass of the width kernel. -/
theorem Data.finite_phase_iff [NeZero μ] (d : Data μ w x) {j : ℝ} (hj : 0 ≤ j) :
    (∃ h : ℕ, 0 < h ∧ widthEnergy (widths μ w x) j h < 0 ∧
      ∀ k : ℕ, 0 < k → widthEnergy (widths μ w x) j h ≤ widthEnergy (widths μ w x) j k) ↔
      ENNReal.ofReal j < ∫⁻ t, ENNReal.ofReal (w t) ∂μ := by
  constructor
  · rintro ⟨h, hp, less, _⟩
    have p : 0 < (h : ℝ) := by exact_mod_cast hp
    have lt : j < widths μ w x h := by
      unfold widthEnergy at less
      by_contra! h
      exact less.not_ge (div_nonneg (sub_nonneg.mpr h) p.le)
    have inc : StrictMono (widths μ w x) := strictMono_nat_of_lt_succ (fun n => (d.shape n).1)
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hj.trans_lt lt)).mpr lt) ?_
    exact ge_of_tendsto d.threshold ((eventually_ge_atTop h).mono fun n hn =>
      ENNReal.ofReal_le_ofReal (inc.monotone hn))
  · intro low
    obtain ⟨n, hn, lt⟩ := ((eventually_ge_atTop 1).and
      (d.threshold.eventually (lt_mem_nhds low))).exists
    have beats : j < widths μ w x n := by
      by_contra! hh
      exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hh)) lt
    have exists_cross := crossing_exists d.sublinear (j := j) ⟨n, hn, beats⟩
    have start : crossing (widths μ w x) 0 ≤ j := by simpa [crossing, widths, profile] using hj
    have shape := fun k => (d.shape k).2
    have band : ∃ h, 0 < h ∧ crossing (widths μ w x) (h-1) ≤ j ∧
        j ≤ crossing (widths μ w x) h := by
      by_cases zero : j = crossing (widths μ w x) 0
      · exact ⟨1, by decide, start, zero.le.trans
          ((crossings_increase _ shape) (show 0 < 1 by decide)).le⟩
      have positive : 0 < Nat.find exists_cross := by
        by_contra! z
        have hz := Nat.eq_zero_of_le_zero z
        exact zero (le_antisymm (hz ▸ Nat.find_spec exists_cross) start)
      exact ⟨Nat.find exists_cross, positive,
        (lt_of_not_ge (Nat.find_min exists_cross (show Nat.find exists_cross - 1 <
          Nat.find exists_cross by omega))).le, Nat.find_spec exists_cross⟩
    obtain ⟨h, pos, a, b⟩ := band
    exact ⟨h, pos, width_beats_constant _ _ pos (d.shape h).1 b,
      fun k pk => (width_band_minimizers _ _ pos pk shape a b).1⟩

end Dipolar.WidthKernel

#print axioms Dipolar.WidthKernel.Data.shape
#print axioms Dipolar.WidthKernel.Data.sublinear
#print axioms Dipolar.WidthKernel.crossing_exists
#print axioms Dipolar.WidthKernel.Data.select
#print axioms Dipolar.WidthKernel.Data.threshold
#print axioms Dipolar.WidthKernel.Data.finite_phase_iff
