module

public import Dipolar.EdgeSeries
public import Dipolar.EdgeMean

/-!
# Hermite interpolation on one edge and a chord bound on the other

The estimates are first made for a single geometric ratio. The exact
remainder on the ordinary edge is positive, including near its two
contact points. The staggered estimate uses the support bound 1/20.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.EdgeConstants Dipolar.EdgeMean Dipolar.EdgeSeries
open Dipolar.PhysicalMix Dipolar.FourierSquare Dipolar.AngularProduct

namespace Dipolar.EdgeInterpolation

def base := dipole π 0
def m := mean edgeSlope
def c := mean curve
def cubic (t : ℝ) := t * (t-1/2)^2
def chord (t : ℝ) := 2*t + t*(t+1)

variable {r t : ℝ}

theorem left (p : 0 < r) (u : r ≤ 1/20) (a : -1 ≤ t) (b : t ≤ 0) :
    chord t / (1-r^2) ≤ line r (1+2*t) - line r 1 := by
  have h : r < 1 := by linarith
  have d := denominator p h (by linarith : 1+2*t ≤ 1)
  have k : 0 < 1-r^2 := by nlinarith
  have l := denominator p h (le_refl 1)
  have e : line r (1+2*t) - line r 1 =
      (2*t + t*(t+1)*(8*r/(1-2*r*(1+2*t)+r^2))) / (1-r^2) := by
    unfold line
    generalize hd : 1-2*r*(1+2*t)+r^2 = D at d ⊢
    generalize hl : 1-2*r*1+r^2 = L at l ⊢
    field_simp
    rw [← hd,← hl]
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ k.le
  have q : 8*r/(1-2*r*(1+2*t)+r^2) ≤ 1 := by
    rw [div_le_iff₀ d]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos p.le b]
  have z := mul_le_mul_of_nonpos_left q (mul_nonpos_of_nonpos_of_nonneg b
    (by linarith : 0 ≤ t+1))
  unfold chord
  linarith only [z]

theorem right_identity (p : 0 < r) (u : r < 1) (b : t ≤ 1) :
    line r (2*t-1) - line r (-1) =
      edgeSlope r*t + curve r*(t*(t-1/2)) +
      (32/((1+r)*(1+r^2)^2*(1-2*r*(2*t-1)+r^2))) * (remainder r * cubic t) := by
  have d := denominator p u (by linarith : 2*t-1 ≤ 1)
  have k := denominator p u (by norm_num : (-1:ℝ) ≤ 1)
  unfold line edgeSlope curve denom remainder cubic
  generalize hd : 1-2*r*(2*t-1)+r^2 = D at d ⊢
  generalize hk : 1-2*r*(-1)+r^2 = K at k ⊢
  field_simp
  rw [← hd,← hk]
  ring

theorem right (p : 0 < r) (u : r < 1) (a : 0 ≤ t) (b : t ≤ 1) :
    edgeSlope r*t + curve r*(t*(t-1/2)) + remainder r * cubic t ≤
      line r (2*t-1) - line r (-1) := by
  rw [right_identity p u b]
  have h : 0 ≤ remainder r :=
    sub_nonneg.mpr (pow_le_pow_of_le_one p.le u.le (by decide))
  have d := denominator p u (by linarith : 2*t-1 ≤ 1)
  have e : (1+r)*(1+r^2)^2*(1-2*r*(2*t-1)+r^2) ≤ 2*(2:ℝ)^2*4 := by
    have i : 1-2*r*(2*t-1)+r^2 ≤ 4 := by nlinarith [mul_nonneg p.le a]
    exact mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by nlinarith) _) (by positivity) (by norm_num)) i d.le (by norm_num)
  refine add_le_add le_rfl ?_
  apply le_mul_of_one_le_left (mul_nonneg h (by unfold cubic; positivity))
  rw [le_div_iff₀ (by positivity)]
  linarith only [e]

theorem left_mean (x : ℝ) (a : -1 ≤ t) (b : t ≤ 0) (e : cos x = 1+2*t) :
    base + Moments.D true 1 * chord t ≤ dipole x π := by
  obtain ⟨i,v⟩ := restriction true x 0
  simp [angle,e] at i v
  have k := (Moments.data true).integrable 1
  rw [base,FourierSquare.swap π 0,add_comm,← le_sub_iff_add_le,v,
    Moments.D,WidthKernel.widths,← integral_mul_const]
  refine integral_mono_ae (k.mul_const _) i ?_
  filter_upwards [valid true,KernelBounds.half_gap] with p hp hu
  have l := mul_le_mul_of_nonneg_left
    (left hp.2.1 (hu.trans StaggerBound.exp_bound) a b) hp.1.le
  refine le_trans (le_of_eq ?_) l
  have u := sub_pos.mpr hp.2.2
  have n := hp.2.1
  have z : 0 < 1 - ratio true p ^ 2 := by nlinarith
  rw [Moments.weight,WidthKernel.profile,pow_one]
  field_simp
  ring

theorem right_mean (x : ℝ) (a : 0 ≤ t) (b : t ≤ 1) (e : cos x = 2*t-1) :
    base + m*t + c*(t*(t-1/2)) + (9/100) * cubic t ≤ dipole x 0 := by
  obtain ⟨i,v⟩ := restriction false x π
  simp [angle,e] at i v
  have z : 0 ≤ cubic t := by unfold cubic; positivity
  have u : m*t + c*(t*(t-1/2)) + mean remainder * cubic t ≤ dipole x 0 - base := by
    have isum : Integrable (fun p => weighted edgeSlope p * t + weighted curve p * (t*(t-1/2)))
        (law false) := (slope_int.mul_const _).add (curve_int.mul_const _)
    rw [base,v,m,c,mean,mean,mean,← integral_mul_const,← integral_mul_const,← integral_mul_const,
      ← integral_add (slope_int.mul_const _) (curve_int.mul_const _),
      ← integral_add isum (rem_int.mul_const _)]
    refine integral_mono_ae (isum.add
      (rem_int.mul_const _)) i ?_
    filter_upwards [valid false] with p hp
    have l := mul_le_mul_of_nonneg_left (right hp.2.1 hp.2.2 a b) hp.1.le
    unfold weighted
    linarith only [l]
  linarith only [u,mul_le_mul_of_nonneg_right EdgeMean.cubic.le z]

theorem tie : dipole (π/2) 0 - base = m/2 := by
  obtain ⟨i,v⟩ := restriction false (π/2) π
  simp [angle] at v
  rw [base,v,m,mean,← integral_div]
  apply integral_congr_ae
  filter_upwards [valid false] with p hp
  have a := hp.2.1
  have h := denominator a hp.2.2 (by norm_num : (-1:ℝ) ≤ 1)
  have q := denominator a hp.2.2 (by norm_num : (0:ℝ) ≤ 1)
  unfold weighted edgeSlope line
  generalize hd : 1-2*ratio false p*(-1)+ratio false p^2 = D at h ⊢
  generalize hk : 1-2*ratio false p*0+ratio false p^2 = K at q ⊢
  field_simp
  rw [← hd,← hk]
  ring

end Dipolar.EdgeInterpolation
