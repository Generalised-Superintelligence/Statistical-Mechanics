module

public import Lattice.PoissonTestCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Moving the derivative through the Poisson integral
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace Lattice.PoissonTest

def slope (y u x : ℝ) : ℝ := -2*y*(x-u)/((x-u)^2+y^2)^2

theorem denominator {y : ℝ} (p : 0 < y) (u x : ℝ) : (x-u)^2+y^2 ≠ 0 := by positivity

theorem continuous_kernel {y : ℝ} (p : 0 < y) :
    Continuous (fun z : ℝ × ℝ => kernel y z.2 z.1) := by
  unfold kernel
  exact continuous_const.div (by fun_prop) (fun z => denominator p _ _)

theorem continuous_slope {y : ℝ} (p : 0 < y) :
    Continuous (fun z : ℝ × ℝ => slope y z.2 z.1) := by
  unfold slope
  exact Continuous.div (by fun_prop) (by fun_prop) (fun z => pow_ne_zero _ (denominator p _ _))

theorem kernel_derivative {y : ℝ} (p : 0 < y) (u x : ℝ) :
    HasDerivAt (kernel y u) (slope y u x) x := by
  have z := (hasDerivAt_const x y).div
    (((hasDerivAt_id' x).sub_const u).pow 2 |>.add_const (y^2)) (denominator p u x)
  convert z using 1
  · rfl
  change -2*y*(x-u)/((x-u)^2+y^2)^2 =
    (0*((x-u)^2+y^2)-y*(2*(x-u)^1*1))/((x-u)^2+y^2)^2
  ring

theorem kernel_location_derivative {y : ℝ} (p : 0 < y) (u x : ℝ) :
    HasDerivAt (fun t => kernel y t x) (-slope y u x) u := by
  have z := (hasDerivAt_const u y).div
    ((((hasDerivAt_id' u).const_sub x).pow 2).add_const (y^2)) (denominator p u x)
  convert z using 1
  · rfl
  change -(-2*y*(x-u)/((x-u)^2+y^2)^2) =
    (0*((x-u)^2+y^2)-y*(2*(x-u)^1*(-1)))/((x-u)^2+y^2)^2
  ring

theorem continuous_kernel_location {y : ℝ} (p : 0 < y) (x : ℝ) :
    Continuous (fun u => kernel y u x) :=
  (continuous_kernel p).comp (continuous_const.prodMk continuous_id)

theorem continuous_slope_location {y : ℝ} (p : 0 < y) (x : ℝ) :
    Continuous (fun u => slope y u x) :=
  (continuous_slope p).comp (continuous_const.prodMk continuous_id)

theorem support_radius {f : ℝ → ℝ} (h : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ |t| → f t = 0 := by
  obtain ⟨r,k⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp h.isBounded
  refine ⟨|r|+1,by positivity,?_⟩
  intro t l
  by_contra! m
  have e := k (subset_closure (show t ∈ Function.support f from m))
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at e
  linarith [le_abs_self r]

theorem slope_integral {f : ℝ → ℝ} (h : ContDiff ℝ 1 f)
    (c : HasCompactSupport f) {y : ℝ} (p : 0 < y) (x : ℝ) :
    (∫ u, slope y u x * f u) / Real.pi = smooth (deriv f) y x := by
  have A := continuous_kernel_location p x
  have B := continuous_slope_location p x
  have D : Continuous (deriv f) := h.continuous_deriv (by norm_num)
  have i : Integrable (fun u => kernel y u x * deriv f u) :=
    (A.mul D).integrable_of_hasCompactSupport c.deriv.mul_left
  have j : Integrable (fun u => -slope y u x * f u) :=
    (B.neg.mul h.continuous).integrable_of_hasCompactSupport c.mul_left
  have k : Integrable (fun u => kernel y u x * f u) :=
    (A.mul h.continuous).integrable_of_hasCompactSupport c.mul_left
  have z := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=fun t => kernel y t x) (v:=f) (u':=fun t => -slope y t x) (v':=deriv f)
    (fun u _ => kernel_location_derivative p u x)
    (fun u _ => (h.differentiable (by norm_num) u).hasDerivAt) i j k
  change (∫ u, kernel y u x * deriv f u) = -(∫ u, -slope y u x * f u) at z
  simp_rw [neg_mul,integral_neg,neg_neg] at z
  rw [physical_integral _ p,z]

theorem trim {f : ℝ → ℝ} {R : ℝ} (r : 0 < R)
    (h : ∀ t : ℝ, R ≤ |t| → f t = 0) :
    (∫ t, f t) = ∫ t in -R..R, f t := by
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← integral_indicator measurableSet_Ioc]
  congr 1
  funext t
  by_cases z : t ∈ Ioc (-R) R
  · rw [indicator_of_mem z]
  rw [indicator_of_notMem z,h t]
  by_contra! m
  have a := abs_lt.mp m
  exact z ⟨a.1,a.2.le⟩

/-- At one positive smoothing scale, the two integral tests approximate
the original function and its first derivative uniformly. -/
theorem approximate_both {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (c : HasCompactSupport f)
    {ε : ℝ} (p : 0 < ε) :
    ∃ y : ℝ, 0 < y ∧ ∀ x : ℝ,
      |(∫ u, kernel y u x * f u) / Real.pi - f x| ≤ ε ∧
      |(∫ u, slope y u x * f u) / Real.pi - deriv f x| ≤ ε := by
  obtain ⟨a,ap,A⟩ := uniform_approx (compact_regular h.continuous c) p
  obtain ⟨b,bp,B⟩ := uniform_approx (compact_regular (h.continuous_deriv (by norm_num)) c.deriv) p
  let y := min a b/2
  have q : 0 < y := half_pos (lt_min ap bp)
  have l : y < a := (half_lt_self (lt_min ap bp)).trans_le (min_le_left _ _)
  have m : y < b := (half_lt_self (lt_min ap bp)).trans_le (min_le_right _ _)
  refine ⟨y,q,fun x => ?_⟩
  rw [← physical_integral f q x,slope_integral h c q x]
  exact ⟨A y ⟨q,l⟩ x,B y ⟨q,m⟩ x⟩

end Lattice.PoissonTest
