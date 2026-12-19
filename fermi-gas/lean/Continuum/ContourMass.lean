module

public import Continuum.SimplePole

/-!
# The jump across the two horizontal lines of a strip
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole
namespace Continuum.ContourMass

def jump (F : ℂ → ℂ) (δ x : ℝ) := F (line x δ) - F (line x (-δ))

def mass (δ w x : ℝ) : ℝ := (1+((x-w)/δ)^2)⁻¹

theorem integrable {δ : ℝ} (d : 0 < δ) (w : ℝ) : Integrable (mass δ w) :=
  ((integrable_comp_div_iff _ d.ne').mpr integrable_inv_one_add_sq).comp_sub_right w

theorem total {δ : ℝ} (d : 0 < δ) (w : ℝ) : ∫ x, mass δ w x = δ*Real.pi := by
  have e := integral_sub_right_eq_self (fun x : ℝ => (1 + (x/δ)^2)⁻¹) w (μ := volume)
  refine e.trans ?_
  rw [Measure.integral_comp_div (fun x : ℝ => (1+x^2)⁻¹) δ,integral_univ_inv_one_add_sq,
    abs_of_pos d,smul_eq_mul]

theorem kernel {δ : ℝ} (d : 0 < δ) (w x : ℝ) (a : ℂ) :
    jump (fun z => a / (z - w)) δ x = (-2*I*a / (δ:ℂ)) * (mass δ w x:ℂ) := by
  have u := sub_ne_zero.mpr (ne (x := x) (w := w) d.ne')
  have v := sub_ne_zero.mpr (ne (x := x) (w := w) (neg_ne_zero.mpr d.ne'))
  have c : (δ:ℂ) ≠ 0 := by exact_mod_cast d.ne'
  have r : 1+(((x:ℂ)-w)/δ)^2 ≠ 0 := by
    exact_mod_cast (show (1:ℝ)+((x-w)/δ)^2 ≠ 0 by positivity)
  unfold jump mass
  push_cast
  rw [← div_eq_mul_inv,eq_div_iff r]
  field_simp
  simp only [line,Complex.ofReal_neg]
  ring_nf
  rw [show I^3 = -I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  ring

theorem finite {δ : ℝ} (d : 0 < δ) (w : ℝ) (a : ℂ) :
    Integrable (jump (fun z => a / (z - w)) δ) := by
  simp_rw [show jump (fun z => a / (z - w)) δ =
    fun x => (-2*I*a / (δ:ℂ)) * (mass δ w x:ℂ) from funext (fun x => kernel d w x a)]
  exact (integrable d w).ofReal.const_mul _

theorem integral {δ : ℝ} (d : 0 < δ) (w : ℝ) (a : ℂ) :
    ∫ x, jump (fun z => a / (z - w)) δ x = -2*Real.pi*I*a := by
  simp_rw [kernel d]
  rw [integral_const_mul,integral_complex_ofReal,total d,Complex.ofReal_mul]
  have c : (δ:ℂ) ≠ 0 := by exact_mod_cast d.ne'
  field_simp

end Continuum.ContourMass
