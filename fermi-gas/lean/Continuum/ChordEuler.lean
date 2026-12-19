module

public import Continuum.ChordEulerLimits
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The Euler--Mascheroni contribution to the chord integral

The finite-cutoff calculation is justified by exhaustion of the positive
ray. Nonnegativity of the kernel proves absolute integrability as a
consequence of that calculation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped Topology
namespace Continuum.ChordEuler

def kernel (x : ℝ) : ℝ :=
  x / Real.sinh x ^ 2 - Real.exp (-2*x) / x

lemma integral_logDensity :
    (∫ t in Ioi (0:ℝ), logDensity t) = -Real.eulerMascheroniConstant := by
  unfold logDensity
  linarith [Real.eulerMascheroniConstant_eq_neg_integral_log]

lemma integrable_logDensity : IntegrableOn logDensity (Ioi (0:ℝ)) := by
  by_contra h
  have hz : (∫ t in Ioi (0:ℝ), logDensity t) = 0 :=
    integral_undef h
  linarith [integral_logDensity, Real.one_half_lt_eulerMascheroniConstant]

private def low (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private def high (n : ℕ) : ℝ := (n : ℝ) + 1
private def window (n : ℕ) : Set ℝ := Ioc (low n) (high n)

private lemma low_pos (n : ℕ) : 0 < low n := by unfold low; positivity

private lemma low_le_high (n : ℕ) : low n ≤ high n := by
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (div_le_one (show (0:ℝ) < (n:ℝ)+1 by positivity)).2 h |>.trans h

private lemma window_subset (n : ℕ) : window n ⊆ Ioi (0:ℝ) :=
  fun _ ht => (low_pos n).trans ht.1

private lemma low_limit : Tendsto low atTop (𝓝[>] (0:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall low_pos⟩

private lemma high_limit : Tendsto high atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  unfold high
  linarith

private lemma cover :
    AECover (volume.restrict (Ioi (0:ℝ))) atTop window := by
  exact (aecover_Ioi_of_Ioi (low_limit.mono_right nhdsWithin_le_nhds)).inter
    (aecover_Iic high_limit)

private lemma integral_window (f : ℝ → ℝ) (n : ℕ) :
    (∫ t in window n, f t ∂volume.restrict (Ioi (0:ℝ))) =
      ∫ t in low n..high n, f t := by
  rw [intervalIntegral.integral_of_le (low_le_high n)]
  unfold window
  have hs : Ioc (low n) (high n) ⊆ Ioi (0:ℝ) := window_subset n
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hs]

private lemma interval_subset (n : ℕ) : uIcc (low n) (high n) ⊆ Ioi (0:ℝ) := by
  rw [uIcc_of_le (low_le_high n)]
  exact fun t ht => (low_pos n).trans_le ht.1

private lemma cutoff_identity (n : ℕ) :
    (∫ t in window n, unitKernel t ∂volume.restrict (Ioi (0:ℝ))) =
      primitive (high n) - primitive (low n) -
        (∫ t in window n, logDensity t ∂volume.restrict (Ioi (0:ℝ))) := by
  rw [integral_window, integral_window]
  have hk : IntervalIntegrable unitKernel volume (low n) (high n) :=
    (unitKernel_continuousOn.mono (interval_subset n)).intervalIntegrable
  have hl : IntervalIntegrable logDensity volume (low n) (high n) :=
    (logDensity_continuousOn.mono (interval_subset n)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => primitive_deriv (interval_subset n ht)) (hk.add hl)
  rw [intervalIntegral.integral_add hk hl] at hftc
  linarith

private lemma cutoff_limit :
    Tendsto (fun n => ∫ t in window n, unitKernel t ∂volume.restrict (Ioi (0:ℝ)))
      atTop (𝓝 (1+Real.eulerMascheroniConstant)) := by
  have htop := primitive_top.comp high_limit
  have hzero := primitive_zero.comp low_limit
  have hlog := cover.integral_tendsto_of_countably_generated integrable_logDensity
  change Tendsto _ _ (𝓝 (∫ t in Ioi (0:ℝ), logDensity t)) at hlog
  rw [integral_logDensity] at hlog
  have h := (htop.sub hzero).sub hlog
  norm_num at h
  refine h.congr (fun n => ?_)
  exact (cutoff_identity n).symm

private lemma window_integrable (n : ℕ) :
    IntegrableOn unitKernel (window n) (volume.restrict (Ioi (0:ℝ))) := by
  have hi : IntervalIntegrable unitKernel volume (low n) (high n) :=
    (unitKernel_continuousOn.mono (interval_subset n)).intervalIntegrable
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (low_le_high n)).1 hi).mono_measure
    Measure.restrict_le_self

private lemma nonneg_ae : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ unitKernel t := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact unitKernel_nonneg ht

theorem integrable_unitKernel : IntegrableOn unitKernel (Ioi (0:ℝ)) :=
  cover.integrable_of_integral_tendsto_of_nonneg_ae _ window_integrable nonneg_ae cutoff_limit

theorem integral_unitKernel :
    (∫ t in Ioi (0:ℝ), unitKernel t) = 1 + Real.eulerMascheroniConstant :=
  cover.integral_eq_of_tendsto (1 + Real.eulerMascheroniConstant) integrable_unitKernel cutoff_limit

lemma kernel_rescale {x : ℝ} (hx : 0 < x) : kernel x = 2 * unitKernel (2*x) := by
  have he := Real.exp_pos (-x)
  have hs : Real.sinh x ≠ 0 := by
    rw [Real.sinh_eq]
    exact div_ne_zero (sub_ne_zero.mpr (ne_of_gt
      (Real.exp_lt_exp.mpr (show -x < x by linarith)))) (by norm_num)
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : Real.exp (-(2*x)) = Real.exp (-x)^2 := by
    rw [show -(2*x) = -x + -x by ring, Real.exp_add, pow_two]
  have hgap : 1 - Real.exp (-(2*x)) = 2 * Real.sinh x * Real.exp (-x) := by
    rw [hsq, Real.sinh_eq]
    calc
      _ = (Real.exp x - Real.exp (-x)) * Real.exp (-x) := by rw [sub_mul, hprod, pow_two]
      _ = _ := by ring
  unfold kernel unitKernel
  rw [show -2*x = -(2*x) by ring, hgap, hsq]
  field_simp

theorem integrable_kernel : IntegrableOn kernel (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun x => unitKernel (2*x)) (Ioi (0:ℝ)) := by
    apply (integrableOn_Ioi_comp_mul_left_iff _ _ (by norm_num : (0:ℝ) < 2)).2
    simpa using integrable_unitKernel
  have h' : IntegrableOn (fun x => 2 * unitKernel (2*x)) (Ioi (0:ℝ)) := h.const_mul 2
  exact h'.congr_fun (fun x hx => (kernel_rescale hx).symm) measurableSet_Ioi

theorem integral_kernel :
    (∫ x in Ioi (0 : ℝ), kernel x) = 1 + Real.eulerMascheroniConstant := by
  calc
    _ = ∫ x in Ioi (0:ℝ), 2 * unitKernel (2*x) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x hx => kernel_rescale hx)
    _ = 2 * ∫ x in Ioi (0:ℝ), unitKernel (2*x) := by rw [integral_const_mul]
    _ = _ := by
      rw [integral_comp_mul_left_Ioi unitKernel 0 (by norm_num : (0:ℝ) < 2), mul_zero,
        smul_eq_mul, integral_unitKernel]
      ring

#print axioms integrable_kernel
#print axioms integral_kernel

end Continuum.ChordEuler
