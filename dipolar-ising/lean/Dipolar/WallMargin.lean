module

public import Dipolar.WallConstants

/-!
# Uniform estimates above the second staggered crossing
-/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.KernelBounds
open Dipolar.StrongPlaquette Dipolar.RectangleSplit
open Dipolar.WidthKernel Dipolar.Moments
namespace Dipolar.WallMargin

def net (p : Space) :=
  3 * (weight true p * profile (ratio true p) 2) -
  2 * (weight true p * profile (ratio true p) 3) - amplitude true p

theorem finite : Integrable net (law true) := by
  have a : Integrable (amplitude true) (law true) := by simpa using PhysicalMix.term_integrable true 0
  exact ((((data true).integrable 2).const_mul 3).sub
    (((data true).integrable 3).const_mul 2)).sub a

theorem value : GibbsStability.exchange true 2 - kernel true 1 = ∫ t, net t ∂law true := by
  have a : Integrable (amplitude true) (law true) := by simpa using PhysicalMix.term_integrable true 0
  have e : kernel true 1 = ∫ t, amplitude true t ∂law true := by simpa using representation true 0
  have b := ((data true).integrable 2).const_mul (3:ℝ)
  have c := ((data true).integrable 3).const_mul (2:ℝ)
  unfold net
  have d := integral_sub (b.sub c) a
  simp only [Pi.sub_apply] at d
  rw [e,d,integral_sub b c,integral_const_mul,integral_const_mul]
  unfold GibbsStability.exchange LineRigidity.crossing D widths
  norm_num

theorem polynomial {r : ℝ} (p : 0 < r) (b : r ≤ 1/20) :
    2 - 13/4*r ≤ (2 - 3*r - 2*r^2 - r^4)/((1+r^2)*(1+r^3)) := by
  rw [le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right b p.le
  have t := mul_le_mul_of_nonneg_right b (pow_nonneg p.le 4)
  linarith only [p,h,t,pow_pos p 3,pow_pos p 4,pow_pos p 6]

theorem pointwise {t : Space} (a : 0 < amplitude true t) (p : 0 < ratio true t)
    (b : ratio true t ≤ 1/20) :
    2 * (amplitude true t * ratio true t ^ 1) -
      13/4 * (amplitude true t * ratio true t ^ 2) ≤ net t := by
  let r := ratio true t
  have v : 0 < r := p
  have u : 0 < 1-r := by unfold r; linarith only [b]
  calc
    _ = amplitude true t * r * (2-13/4*r) := by unfold r; ring
    _ ≤ amplitude true t * r * ((2-3*r-2*r^2-r^4)/((1+r^2)*(1+r^3))) :=
      mul_le_mul_of_nonneg_left (polynomial p b) (mul_pos a p).le
    _ = net t := by
      unfold net weight profile
      change _ = 3 * (amplitude true t / (1-r)^2 * ((1-r^2)/(1+r^2))) -
        2 * (amplitude true t / (1-r)^2 * ((1-r^3)/(1+r^3))) - amplitude true t
      field_simp
      ring

theorem lower : 46/1000 < 4 * (GibbsStability.exchange true 2 - kernel true 1) := by
  have h : 2 * kernel true 2 - 13/4 * kernel true 3 ≤ ∫ t, net t ∂law true := by
    have u := representation true 1
    have v := representation true 2
    rw [show (↑(1:ℕ):ℝ)+1 = 2 by norm_num] at u
    rw [show (↑(2:ℕ):ℝ)+1 = 3 by norm_num] at v
    have s := (PhysicalMix.term_integrable true 1).const_mul (2:ℝ)
    have t := (PhysicalMix.term_integrable true 2).const_mul (13/4:ℝ)
    rw [u,v,← integral_const_mul,← integral_const_mul,← integral_sub s t]
    apply integral_mono_ae (s.sub t) finite
    filter_upwards [valid true,half_gap] with p k w
    exact pointwise k.1 k.2.1 (w.trans StaggerBound.exp_bound)
  rw [value]
  linarith only [h,WallConstants.second,WallConstants.third]

theorem above {h : ℕ} (p : 2 ≤ h) :
    46/1000 < 4 * (GibbsStability.exchange true h - kernel true 1) := by
  have k : GibbsStability.exchange true 2 ≤ GibbsStability.exchange true h :=
    (crossing_order true).monotone p
  linarith only [lower,k]

theorem below {h : ℕ} (p : 0 < h) : GibbsStability.exchange true h < 444/1000 := by
  have l : GibbsStability.exchange true h < threshold :=
    (LinePhase.below_width true p).trans (LinePhase.width_lt h)
  linarith only [l,StaggerBound.sharp_excess,FirstKernel.first]

end Dipolar.WallMargin
