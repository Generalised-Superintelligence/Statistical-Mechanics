module

public import Continuum.MovingInterval

/-!
# The resolution of a threshold

Keep the smaller of a unit bound and the density estimate. Its product
with the width of the band is controlled by the displacement.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.ThresholdSpectrum Continuum.ThresholdOverlap Continuum.MovingInterval
namespace Continuum.ThresholdProfile

structure Regular (m : Measure ℝ) (K : ℝ) : Prop where
  one : 1 ≤ K
  finite : Integrable (fun u => |u|) m
  mean : (∫ u, |u| ∂m) ≤ K
  density : ∀ a b, |survival m 1 a - survival m 1 b| ≤ K*|a-b|
  outside : ∀ a b, 0 < a*b →
    min |a| |b| * |survival m 1 a - survival m 1 b| ≤ K*|a-b|

variable {m : Measure ℝ} [IsProbabilityMeasure m] {K H δ : ℝ}

theorem scale (m : Measure ℝ) (p : 0 < δ) (a : ℝ) :
    survival m δ a = survival m 1 (a/δ) := by
  unfold survival
  apply integral_congr_ae
  exact ae_of_all _ fun u => by simp [step,div_lt_iff₀ p,mul_comm]

omit [IsProbabilityMeasure m] in
theorem off (b : Regular m K) (p : 0 < δ) {s t : ℝ} (h : 0 < s*t) :
    min |s| |t| * |survival m δ s - survival m δ t| ≤ K*|s-t| := by
  have z := b.outside (s/δ) (t/δ) (by rw [div_mul_div_comm]; positivity)
  rw [← sub_div,abs_div,abs_div,abs_div,abs_of_pos p,min_div_div_right p.le,
    div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff_of_pos_right p] at z
  rwa [scale m p,scale m p]

def resolution (K δ H : ℝ) := min 1 (K^2 * H/δ)

theorem positive (p : 0 < δ) (h : 0 ≤ H) (K : ℝ) : 0 ≤ resolution K δ H := by
  unfold resolution
  positivity

theorem cap (p : 0 < δ) (h : 0 ≤ H) (K : ℝ) :
    resolution K δ H * (δ + H) ≤ (K^2+1)*H := by
  rw [mul_add,add_mul]
  exact add_le_add ((le_div_iff₀ p).mp (min_le_right _ _))
    (mul_le_mul_of_nonneg_right (min_le_left _ _) h)

theorem change (b : Regular m K) (p : 0 < δ) {s t : ℝ} (h : |s-t| ≤ K*H) :
    |survival m δ s - survival m δ t| ≤ resolution K δ H := by
  have k := zero_le_one.trans b.one
  refine le_min ?_ ?_
  · have a := range m δ s
    have d := range m δ t
    rw [mem_Icc] at a d
    grind
  rw [scale m p,scale m p]
  refine (b.density _ _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos p,← mul_div_assoc,sq,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h k) p.le

def extent (K δ H u : ℝ) := K*(δ*|u|+H)

theorem extent_int (b : Regular m K) (δ H : ℝ) : Integrable (extent K δ H) m :=
  ((b.finite.const_mul _).add (integrable_const _)).const_mul _

theorem average (b : Regular m K) (p : 0 < δ) (h : 0 ≤ H) :
    (∫ u, extent K δ H u ∂m) ≤ K^2*(δ+H) := by
  have k := zero_le_one.trans b.one
  unfold extent
  rw [integral_const_mul,integral_add (b.finite.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul,sq,mul_assoc,mul_add K δ H]
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_mul_of_nonneg_left b.mean p.le).trans_eq (mul_comm δ K))
    (le_mul_of_one_le_left h b.one)) k

end Continuum.ThresholdProfile
