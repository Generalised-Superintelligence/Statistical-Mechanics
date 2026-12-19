module

public import Continuum.LogisticContour
public import Continuum.StripTransfer

/-!
# A common complex parametrization of the real resolvents
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole
namespace Continuum.LogisticResolvent

def den (z : ℂ) (t : ℝ) : ℂ := t + (1-t) * Complex.exp z

def R (z : ℂ) (t : ℝ) := (t:ℂ) / den z t

def slope (z : ℂ) (t : ℝ) := Complex.exp z / den z t ^ 2

def scale (x t : ℝ) := t+(1-t)*Real.exp x

def tilt (z : ℂ) := Complex.exp (- (z.im:ℂ)/2*I)

theorem unit (z : ℂ) : ‖tilt z‖ = 1 := by
  simp [tilt,Complex.norm_exp]

theorem project (z : ℂ) (t : ℝ) :
    (tilt z * den z t).re = Real.cos (z.im/2) * scale z.re t := by
  rw [den,mul_add,← mul_assoc, mul_comm (tilt z) (1-(t:ℂ)),mul_assoc (1-(t:ℂ)),
    tilt,← Complex.exp_add]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im,Complex.sub_re,Complex.sub_im,Complex.exp_re,
    Complex.mul_I_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.neg_re,Complex.neg_im,neg_div,Real.cos_neg]
  simp [scale]
  ring_nf

theorem positive {w : ℝ} (p : 0 ≤ w) (u : w < Real.pi) :
    0 < Real.cos (w/2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩

theorem scale_pos {t : ℝ} (k : t ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 < scale x t := by
  rcases k.1.eq_or_lt with a|a
  · rw [← a]; simp [scale,Real.exp_pos]
  exact add_pos_of_pos_of_nonneg a (mul_nonneg (sub_nonneg.mpr k.2) (Real.exp_nonneg _))

theorem lower {z : ℂ} {t w : ℝ} (a : |z.im| ≤ w) (u : w < Real.pi)
    (k : t ∈ Icc (0:ℝ) 1) : Real.cos (w/2) * scale z.re t ≤ ‖den z t‖ := by
  have e := (le_abs_self _).trans (Complex.abs_re_le_norm (tilt z * den z t))
  rw [project,norm_mul,unit,one_mul] at e
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (scale_pos k _).le) e
  rw [← Real.cos_abs,← Real.cos_abs (z.im/2),abs_of_nonneg
    (show 0 ≤ w/2 by linarith [abs_nonneg z.im])]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem nonzero {z : ℂ} {t : ℝ} (p : |z.im| < Real.pi) (k : t ∈ Icc (0:ℝ) 1) :
    den z t ≠ 0 :=
  norm_pos_iff.mp ((mul_pos (positive (abs_nonneg _) p) (scale_pos k _)).trans_le
    (lower le_rfl p k))

theorem bounded {z : ℂ} {t w : ℝ} (a : |z.im| ≤ w) (u : w < Real.pi)
    (k : t ∈ Icc (0:ℝ) 1) : ‖R z t‖ ≤ (Real.cos (w/2))⁻¹ := by
  have c := positive ((abs_nonneg _).trans a) u
  rw [R,norm_div,Complex.norm_real,Real.norm_of_nonneg k.1,← one_div]
  rw [div_le_div_iff₀ (norm_pos_iff.mpr (nonzero (a.trans_lt u) k)) c,one_mul,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr k.2) (Real.exp_nonneg _))) c.le) (lower a u k)

theorem derivative {z : ℂ} {t : ℝ} (p : |z.im| < Real.pi) (k : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (R z) (slope z t) t := by
  have h : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have g : HasDerivAt (den z) (1+(-1)*Complex.exp z) t :=
    h.add ((h.const_sub (1:ℂ)).mul_const (Complex.exp z))
  have a := h.div g (nonzero p k)
  have e : ((1:ℂ)*den z t - t * (1 + -1 * Complex.exp z)) = Complex.exp z := by
    unfold den
    ring
  rw [e] at a
  exact a

theorem analytic {z : ℂ} {t : ℝ} (p : |z.im| < Real.pi) (k : t ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℂ (fun s => slope s t) z := by
  have f : AnalyticAt ℂ (fun s => den s t) z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id.cexp)
  exact analyticAt_id.cexp.div (f.pow 2) (pow_ne_zero 2 (nonzero p k))

theorem continuous {y : ℝ} {t : ℝ} (u : |y| < Real.pi)
    (k : t ∈ Icc (0:ℝ) 1) : Continuous fun x => R (line x y) t := by
  unfold R
  refine continuous_const.div ?_ (fun x => nonzero (by simpa using u) k)
  unfold den line
  fun_prop

end Continuum.LogisticResolvent
