module

public import Continuum.SinhWindow
public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral

/-!
# Monotonicity and limiting values of the thermal window
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter Topology
open Continuum.SinhWindow
namespace Lattice.CrossKernel

theorem weight_continuous : ContinuousOn weight (Ioi 0) := by
  unfold weight
  exact (continuous_id.continuousOn.div continuous_sinh.continuousOn
    (fun x hx => sinh_ne_zero.mpr (mem_Ioi.mp hx).ne')).pow 2

theorem weight_locally_integrable : LocallyIntegrableOn weight (Ioi 0) :=
  weight_continuous.locallyIntegrableOn measurableSet_Ioi

theorem weight_zero_limit : Tendsto weight (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => sinh x/x) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using (hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hi : Tendsto (fun x : ℝ => (sinh x/x)⁻¹) (𝓝[>] 0) (𝓝 (1:ℝ)⁻¹) := h.inv₀ one_ne_zero
  unfold weight
  simpa only [inv_div,inv_one,one_pow] using hi.pow 2

theorem weight_infty_limit : Tendsto weight atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun x => (Continuum.SinhWindow.range x).1) (g := fun x => 2/x)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hp : 0 < x := zero_lt_one.trans_le hx
    apply (le_div_iff₀ hp).mpr
    simpa only [abs_of_pos hp] using decay x
  · simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul 2

theorem sinh_le_x_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x*cosh x := by
  have hd (x : ℝ) : HasDerivAt (fun y => y*cosh y-sinh y) (x*sinh x) x := by
    convert ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1
    · funext y
      simp only [Pi.mul_apply,Pi.sub_apply,id]
    · simp only [id]
      ring
  have hc : Continuous (fun y : ℝ => y*cosh y-sinh y) := by fun_prop
  have hm : MonotoneOn (fun y : ℝ => y*cosh y-sinh y) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hc.continuousOn
      (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => by
        rw [interior_Ici] at hy
        exact mul_nonneg hy.le (sinh_nonneg_iff.mpr hy.le))
  have h := hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hx) hx
  simpa using (sub_nonneg.mp (by simpa using h : 0 ≤ x*cosh x-sinh x))

theorem sinh_div_monotone : MonotoneOn (fun x : ℝ => sinh x/x) (Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ => sinh x/x) (Ioi 0) :=
    continuous_sinh.continuousOn.div continuous_id.continuousOn (fun x hx => (mem_Ioi.mp hx).ne')
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) hc
    (f' := fun x => (cosh x*x-sinh x)/x^2)
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hd := (hasDerivAt_sinh x).div (hasDerivAt_id x) (mem_Ioi.mp hx).ne'
    convert hd.hasDerivWithinAt using 1
    · rfl
    · simp only [id,mul_one]
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    rw [mul_comm (cosh x),div_nonneg_iff]
    exact Or.inl ⟨sub_nonneg.mpr (sinh_le_x_cosh (mem_Ioi.mp hx).le),sq_nonneg _⟩

theorem weight_antitone : AntitoneOn weight (Ioi 0) := by
  intro x hx y hy hxy
  have h := sinh_div_monotone hx hy hxy
  have hp : 0 < sinh x/x := div_pos (sinh_pos_iff.mpr hx) hx
  have r := inv_anti₀ hp h
  simp only [inv_div] at r
  unfold weight
  exact pow_le_pow_left₀ (div_nonneg hy.le (sinh_nonneg_iff.mpr hy.le)) r 2

theorem kernel_even (a t : ℝ) : kernel a (-t) = kernel a t := by simp [kernel,mul_neg,div_neg]

theorem kernel_weight (a : ℝ) {t : ℝ} (ht : t ≠ 0) : kernel a t = weight (a*t)/t^2 := by
  rw [kernel,weight,div_pow,div_pow,mul_pow]
  field_simp

theorem kernel_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (t : ℝ) :
    kernel b t ≤ kernel a t := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · have ht' : 0 < -t := neg_pos.mpr ht
    rw [← kernel_even b t,← kernel_even a t]
    rw [kernel_weight b ht'.ne',kernel_weight a ht'.ne']
    exact div_le_div_of_nonneg_right (weight_antitone (mul_pos ha ht')
      (mul_pos (ha.trans_le hab) ht') (mul_le_mul_of_nonneg_right hab ht'.le)) (sq_nonneg _)
  · simp [ht,kernel]
  · rw [kernel_weight b ht.ne',kernel_weight a ht.ne']
    exact div_le_div_of_nonneg_right (weight_antitone (mul_pos ha ht)
      (mul_pos (ha.trans_le hab) ht) (mul_le_mul_of_nonneg_right hab ht.le)) (sq_nonneg _)

end Lattice.CrossKernel
