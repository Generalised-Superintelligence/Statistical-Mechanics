module

public import Continuum.ThresholdProfile

/-!
# A translated threshold with a second-order error

A change in the translated indicator forces the original coordinate
into a short interval about the translated threshold. Absorbing the
error gives a radius affine in the absolute threshold.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.ThresholdSpectrum Continuum.ThresholdOverlap Continuum.MovingInterval
open Continuum.ThresholdProfile
namespace Continuum.ThresholdError

variable {m : Measure ℝ} [IsProbabilityMeasure m] {K H δ : ℝ}

def radius (K δ H u : ℝ) := 4*K*H*extent K δ H u

def majorant (m : Measure ℝ) (K δ H l : ℝ) :=
  mass m (fun u => δ*u-l) (radius K δ H) (fun _ => 1)

theorem contain (k : 1 ≤ K) (p : 0 < δ) (h : 0 ≤ H) (d : K*H ≤ 1/2)
    {s t l u : ℝ} (a : |l| ≤ K*H) (b : |t-(s+l)| ≤ K*H*(|s|+H))
    (z : step δ t u ≠ step δ (s+l) u) :
    |s-(δ*u-l)| ≤ radius K δ H u := by
  have kp := zero_le_one.trans k
  have e : |s-(δ*u-l)| ≤ |t-(s+l)| := by unfold step at z; grind
  have w : |s| ≤ |s-(δ*u-l)| + (δ*|u|+K*H) := by
    have v := abs_sub (δ*u) l
    rw [abs_mul,abs_of_pos p] at v
    linarith only [v,a,abs_sub_abs_le_abs_sub s (δ*u-l)]
  have c := mul_le_mul_of_nonneg_left w (mul_nonneg kp h)
  have q := mul_le_mul_of_nonneg_right d (abs_nonneg (s-(δ*u-l)))
  have g := mul_le_mul_of_nonneg_left
    (show δ*|u|+K*H+H ≤ 2*extent K δ H u from by
      unfold extent
      nlinarith only [le_mul_of_one_le_left (mul_nonneg p.le (abs_nonneg u)) k,
        le_mul_of_one_le_left h k, mul_nonneg p.le (abs_nonneg u)]) (mul_nonneg kp h)
  unfold radius
  linarith only [e,b,c,q,g]

theorem covers (k : 1 ≤ K) (p : 0 < δ) (h : 0 ≤ H) (d : K*H ≤ 1/2)
    {s t l : ℝ} (a : |l| ≤ K*H) (b : |t-(s+l)| ≤ K*H*(|s|+H)) :
    |survival m δ t - survival m δ (s+l)| ≤ majorant m K δ H l s :=
  MovingInterval.dominate m (by fun_prop) (by unfold radius extent; fun_prop)
    (fun _ => contain k p h d a b)

theorem estimate (b : Regular m K) (p : 0 < δ) (h : 0 ≤ H) (l : ℝ) :
    Integrable (majorant m K δ H l) ∧
    (∫ s, majorant m K δ H l s) ≤ 8*K^3*H*(δ+H) := by
  have k := zero_le_one.trans b.one
  have i : Integrable (fun u => 1 * radius K δ H u) m :=
    ((extent_int b δ H).const_mul _).const_mul _
  obtain ⟨j,w⟩ := compute m (c := fun u => δ*u-l) (r := radius K δ H)
    (w := fun _ => 1) (by fun_prop) (by unfold radius extent; fun_prop) measurable_const
    (fun u => by unfold radius extent; positivity) i
  refine ⟨j,?_⟩
  rw [majorant,w]
  simp only [one_mul,radius,integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left (average b p h) (show 0 ≤ 2*K*H by positivity)]

end Continuum.ThresholdError
