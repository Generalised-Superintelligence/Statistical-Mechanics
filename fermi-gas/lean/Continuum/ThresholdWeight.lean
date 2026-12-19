module

public import Continuum.ThresholdError

/-!
# The weighted error from the volume element

One factor of the linearized increment supplies a bound on its height.
For the other, integrate a rectangle of height proportional to the
threshold size and width proportional to the displacement.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.ThresholdSpectrum Continuum.ThresholdOverlap Continuum.MovingInterval
open Continuum.ThresholdProfile
open Continuum.ThresholdError
namespace Continuum.ThresholdWeight

variable {m : Measure ℝ} [IsProbabilityMeasure m] {K H δ : ℝ}

def weighted (m : Measure ℝ) (K δ H : ℝ) :=
  mass m (fun u => δ*u) (fun _ => K*H) (extent K δ H)

theorem estimate (b : Regular m K) (p : 0 < δ) (h : 0 ≤ H) :
    Integrable (weighted m K δ H) ∧
    (∫ s, weighted m K δ H s) ≤ 2*K^3*H*(δ+H) := by
  have k := zero_le_one.trans b.one
  obtain ⟨j,w⟩ := compute m (c := fun u => δ*u) (r := fun _ => K*H)
    (w := extent K δ H) (by fun_prop) measurable_const (by unfold extent; fun_prop)
    (fun _ => by positivity) ((extent_int b δ H).mul_const _)
  refine ⟨j,?_⟩
  rw [weighted,w,integral_mul_const]
  linarith only [mul_le_mul_of_nonneg_left (average b p h) (show 0 ≤ K*H by positivity)]

theorem envelope (b : Regular m K) (p : 0 < δ) (h : 0 ≤ H) {l : ℝ}
    (a : |l| ≤ K*H) (s : ℝ) :
    |s| * |survival m δ s - survival m δ (s+l)| ≤ weighted m K δ H s := by
  have k := zero_le_one.trans b.one
  have i := (bounded m δ s).sub (bounded m δ (s+l))
  rw [survival,survival,← integral_sub (bounded m _ _) (bounded m _ _),← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (μ := m)
    (fun u => step δ s u - step δ (s+l) u)) (abs_nonneg s)).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (i.norm.const_mul _) (MovingInterval.integrable m
    (c := fun u => δ*u) (by fun_prop) measurable_const (extent_int b δ H) _) fun u => ?_
  simp only [Real.norm_eq_abs]
  by_cases w : step δ s u = step δ (s+l) u
  · rw [w,sub_self,abs_zero,mul_zero]
    exact mul_nonneg (by unfold extent; positivity) (MovingInterval.nonneg ..)
  have j : |s-δ*u| ≤ K*H := by unfold step at w; grind
  rw [cover,ite_eq_left j,mul_one]
  have q := limits δ s u
  have r := limits δ (s+l) u
  rw [mem_Icc] at q r
  have y := abs_sub_abs_le_abs_sub s (δ*u)
  rw [abs_mul,abs_of_pos p] at y
  refine (mul_le_of_le_one_right (abs_nonneg s) (by grind)).trans ?_
  unfold extent
  nlinarith only [j,y,le_mul_of_one_le_left (mul_nonneg p.le (abs_nonneg u)) b.one]

theorem quadratic (b : Regular m K) (p : 0 < δ) (h : 0 ≤ H) {l : ℝ}
    (a : |l| ≤ K*H) (s : ℝ) :
    |s| * (survival m δ s - survival m δ (s+l))^2 ≤
      resolution K δ H * weighted m K δ H s := by
  rw [← sq_abs,sq,mul_left_comm]
  exact mul_le_mul (change b p (by simpa using a)) (envelope b p h a s) (by positivity)
    (positive p h _)

end Continuum.ThresholdWeight
