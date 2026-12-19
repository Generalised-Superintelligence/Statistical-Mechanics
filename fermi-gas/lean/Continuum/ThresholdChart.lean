module

public import Continuum.ThresholdWeight

/-!
# Freezing the Jacobian and the normal speed

All errors below are uniform in the positive width. Extend the
Jacobian by zero outside the band. The shifted coordinate is only
constrained on its support.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.ThresholdSpectrum Continuum.ThresholdOverlap Continuum.MovingInterval
open Continuum.ThresholdProfile
open Continuum.ThresholdError
namespace Continuum.ThresholdChart

variable {m : Measure ℝ} [IsProbabilityMeasure m] {K H δ : ℝ}

structure Line (K H l c : ℝ) (j t : ℝ → ℝ) : Prop where
  slope : |l| ≤ K*H
  jacobian : ∀ s, |j s| ≤ K
  variation : ∀ s, |j s-c| ≤ K*|s|
  shift : ∀ s, j s ≠ 0 → |t s-s| ≤ K*H
  remainder : ∀ s, j s ≠ 0 → |t s-(s+l)| ≤ K*H*(|s|+H)

def bound (m : Measure ℝ) (K δ H l s : ℝ) :=
  K * resolution K δ H *
    (2 * majorant m K δ H l s + ThresholdWeight.weighted m K δ H s)

def price (K : ℝ) := 18*K^4*(K^2+1)

variable {l c : ℝ} {j t : ℝ → ℝ}

theorem frozen (b : Regular m K) (p : 0 < δ) (h : 0 ≤ H) (d : K*H ≤ 1/2)
    (r : Line K H l c j t) (s : ℝ) :
    |j s * ((survival m δ s-survival m δ (t s))^2 -
      (survival m δ s-survival m δ (s+l))^2)| ≤
      K * (2 * resolution K δ H * majorant m K δ H l s) := by
  have k := zero_le_one.trans b.one
  have f := positive p h K
  by_cases w : j s = 0
  · have a : 0 ≤ majorant m K δ H l s :=
      integral_nonneg (fun u => mul_nonneg zero_le_one (MovingInterval.nonneg ..))
    rw [w,zero_mul,abs_zero]
    positivity
  have a := covers (m := m) b.one p h d r.slope (r.remainder s w)
  have x := change (m := m) b p (s := s) (t := t s) (by rw [abs_sub_comm]; exact r.shift s w)
  have y := change (m := m) b p (s := s) (t := s+l) (by simpa using r.slope)
  rw [abs_mul,sq_sub_sq,abs_mul,show survival m δ s - survival m δ (t s) -
    (survival m δ s - survival m δ (s+l)) =
    survival m δ (s+l) - survival m δ (t s) by ring,abs_sub_comm (survival m δ (s+l))]
  refine mul_le_mul (r.jacobian s) ?_ (by positivity) k
  exact mul_le_mul ((abs_add_le _ _).trans ((add_le_add x y).trans_eq
    (two_mul _).symm)) a (abs_nonneg _) (by positivity)

theorem point (b : Regular m K) (p : 0 < δ) (h : 0 ≤ H) (d : K*H ≤ 1/2)
    (r : Line K H l c j t) (s : ℝ) :
    |j s * (survival m δ s-survival m δ (t s))^2 -
      c * (survival m δ s-survival m δ (s+l))^2| ≤ bound m K δ H l s := by
  have f := frozen b p h d r s
  have g := ThresholdWeight.quadratic b p h r.slope s
  have k := zero_le_one.trans b.one
  have w : |(j s-c) * (survival m δ s-survival m δ (s+l))^2| ≤
      K * (resolution K δ H * ThresholdWeight.weighted m K δ H s) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (survival m δ s-survival m δ (s+l)))]
    refine (mul_le_mul_of_nonneg_right (r.variation s) (sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left g k
  rw [show ∀ x y : ℝ, j s*x-c*y = j s*(x-y)+(j s-c)*y by intros; ring]
  unfold bound
  exact (abs_add_le ..).trans ((add_le_add f w).trans_eq (by ring))

theorem total (b : Regular m K) (p : 0 < δ) (h : 0 ≤ H) (l : ℝ) :
    Integrable (bound m K δ H l) ∧ (∫ s, bound m K δ H l s) ≤ price K * H^2 := by
  have k := zero_le_one.trans b.one
  have q := positive p h K
  obtain ⟨i,w⟩ := estimate b p h l
  obtain ⟨u,v⟩ := ThresholdWeight.estimate b p h
  refine ⟨((i.const_mul 2).add u).const_mul _,?_⟩
  unfold bound price
  rw [integral_const_mul,integral_add (i.const_mul 2) u,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left w
    (by norm_num : (0:ℝ) ≤ 2)) v) (mul_nonneg k q)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (cap p h K) (show 0 ≤ 18*K^4*H by positivity)]

def slice (m : Measure ℝ) (δ : ℝ) (j t : ℝ → ℝ) (s : ℝ) :=
  j s * (survival m δ s - survival m δ (t s))^2

theorem compare (b : Regular m K) (p : 0 < δ) (h : 0 ≤ H) (d : K*H ≤ 1/2)
    (r : Line K H l c j t) (mj : Measurable j) (mt : Measurable t) :
    Integrable (slice m δ j t) ∧
    |(∫ s, slice m δ j t s) - c * RayFormula.gap (fun u => window m (δ*u)) l| ≤
      price K * H^2 := by
  let f := fun s => c * (survival m δ s-survival m δ (s+l))^2
  have i : Integrable f := (ThresholdOverlap.finite m δ l).const_mul c
  have a := (ThresholdOverlap.monotone m δ).measurable
  obtain ⟨q,v⟩ := total b p h l
  have e : ∀ s, ‖slice m δ j t s - f s‖ ≤ bound m K δ H l s := by
    intro s
    rw [Real.norm_eq_abs]
    exact point b p h d r s
  have u : Integrable (fun s => slice m δ j t s - f s) :=
    q.mono' (by unfold slice f; fun_prop) (ae_of_all _ e)
  have k : Integrable (slice m δ j t) := by
    change Integrable (slice m δ j t - f) at u
    simpa only [sub_add_cancel] using u.add i
  refine ⟨k,?_⟩
  rw [← dual,← integral_const_mul,← integral_sub k i,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono u.norm q e).trans v)

theorem speed {v : ℝ} (a : 0 < v) (δ z : ℝ) :
    v⁻¹ * RayFormula.gap (fun t => window m (δ*t)) (v*z) =
      RayFormula.gap (fun t => window m (δ/v*t)) z := by
  rw [gap,gap,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only [overlap]
  have w : δ*(y.1-y.2) = v*(δ/v*(y.1-y.2)) := by field_simp
  rw [w,abs_mul,abs_mul,abs_of_pos a,← mul_sub]
  conv_rhs => rw [← inv_mul_cancel_left₀ a.ne' (max _ _),mul_max_of_nonneg _ _ a.le,mul_zero]

end Continuum.ThresholdChart
