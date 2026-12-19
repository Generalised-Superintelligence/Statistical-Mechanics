module

public import Continuum.StripContour

/-!
# Recovering a strip test by a pair of logistic resolvents
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole
open Continuum.ContourMass (jump)
namespace Continuum.LogisticContour

structure Test (H : ℂ → ℂ) (δ b C : ℝ) : Prop where
  width : 0 < δ
  narrow : δ < Real.pi
  rate : 0 < b
  bound : 0 ≤ C
  analytic : ∀ z : ℂ, |z.im| ≤ δ → AnalyticAt ℂ H z
  decay : ∀ z : ℂ, |z.im| ≤ δ → ‖H z‖ ≤ C * Real.exp (-(b*|z.re|))

variable {H : ℂ → ℂ} {δ b C : ℝ}

theorem large {x w y : ℝ} (h : |w| + 2 ≤ |x|) :
    1/2 ≤ ‖1 - translated w (line x y)‖ := by
  have t := abs_norm_sub_norm_le (1:ℂ) (translated w (line x y))
  rw [norm_one,translated,Complex.norm_exp,Complex.sub_re,re,Complex.ofReal_re] at t
  refine le_trans ?_ t
  have a : 2 ≤ |x-w| := le_trans (by linarith) (abs_sub_abs_le_abs_sub x w)
  rcases le_abs.mp a with l|l
  · exact le_trans (by linarith [Real.add_one_le_exp (x-w)]) (neg_le_abs _)
  · have k := Real.add_one_le_exp (-(x-w))
    rw [Real.exp_neg] at k
    have v : (2:ℝ) ≤ (Real.exp (x-w))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at v
    exact le_trans (by linarith) (le_abs_self _)

theorem sides (t : Test H δ b C) (w : ℝ) {l : Filter ℝ}
    (a : Tendsto abs l atTop) :
    Tendsto (StripContour.vertical (regular H w) δ) l (𝓝 0) := by
  have k := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (a.const_mul_atTop t.rate))
  have j : Tendsto (fun x => |x| - |w|) l atTop := by
    simp_rw [sub_eq_add_neg]
    exact a.atTop_add tendsto_const_nhds
  have e := (k.const_mul (2*C)).add (tendsto_const_nhds (x := ‖H w‖) |>.div_atTop j)
  rw [mul_zero,add_zero] at e
  refine StripContour.ends t.width e ?_
  filter_upwards [a.eventually (eventually_ge_atTop (|w|+2))] with x h
  change |w|+2 ≤ |x| at h
  intro y hy
  have u : line x y ≠ (w:ℂ) := by
    intro eq
    have r : x = w := by simpa using congrArg Complex.re eq
    rw [r] at h
    linarith
  have i : |(line x y).im| ≤ δ := by simpa
  rw [split H (i.trans_lt t.narrow) u]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_div]
    have d := t.decay _ i
    rw [re] at d
    refine (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num : (0:ℝ)<1/2)
      (large (y:=y) h)).trans ?_
    refine (div_le_div_of_nonneg_right d (by norm_num : (0:ℝ)≤1/2)).trans ?_
    change _ ≤ 2*C*Real.exp (-(b*|x|))
    exact le_of_eq (by ring)
  · rw [norm_div]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by linarith)
    have r := Complex.abs_re_le_norm (line x y - w)
    rw [Complex.sub_re,re,Complex.ofReal_re] at r
    exact (abs_sub_abs_le_abs_sub x w).trans r

/-- The difference of the two kernels is integrable even though the
subtracted simple pole need not be integrable on a single line. -/
theorem identity (t : Test H δ b C) (w : ℝ)
    (j : Integrable (jump (fun z => H z / (1-translated w z)) δ)) :
    (∫ x, jump (fun z => H z / (1-translated w z)) δ x) = 2*Real.pi*I*H w := by
  have e : jump (regular H w) δ = fun x =>
      jump (fun z => H z / (1-translated w z)) δ x +
      jump (fun z => H w / (z-w)) δ x := by
    funext x
    unfold jump
    rw [split H (by simpa [abs_of_pos t.width] using t.narrow) (ne t.width.ne'),
      split H (by simpa [abs_of_pos t.width] using t.narrow)
        (ne (neg_ne_zero.mpr t.width.ne'))]
    abel
  have q := ContourMass.finite t.width w (H w)
  have r := StripContour.translate t.width
    (fun z h => (analytic (t.analytic z h) w (h.trans_lt t.narrow)).differentiableAt)
    (by rw [e]; exact j.add q)
    (sides t w tendsto_abs_atBot_atTop) (sides t w tendsto_abs_atTop_atTop)
  rw [e,integral_add j q,ContourMass.integral t.width] at r
  linear_combination r

end Continuum.LogisticContour
