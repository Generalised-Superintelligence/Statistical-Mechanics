module

public import Continuum.TraceExcess
public import Continuum.LogisticCoordinate
public import Continuum.WeightedPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Controlled endpoint derivatives

The contour representation gives a fractional power majorant for
the entropy derivative. This is the norm in which polynomial tests
will be approximated.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Continuum
open Continuum.ResolventWeight (weight loss)
open Continuum.LogisticTransform (ray ray_finite)
open Continuum.TestDerivative (kernel)
open Continuum.SpectrumCount (domain)
open scoped Classical
namespace Lattice.ColdTransfer

theorem kernel_integral_bound {H : ℂ → ℂ} {δ b C u y t r : ℝ}
    (e : LogisticContour.Test H δ b C) (hu : |u| ≤ δ) (hy : |y| < Real.pi)
    (ht : t ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (hb : r < b) :
    ‖∫ x, kernel H u y t x‖ ≤ C * loss |y| * (∫ x, ray (b-r) x) * weight r t := by
  have h := ((ray_finite (sub_pos.mpr hb)).const_mul (C * loss |y|)).mul_const (weight r t)
  refine (norm_integral_le_of_norm_le h (ae_of_all _ fun x => ?_)).trans_eq ?_
  · exact TestDerivative.pointwise e hu hy ht x hr
  · rw [integral_mul_const, integral_const_mul]

theorem entropy_derivative_bound {α : ℝ} (hα : 0 < α) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioo (0:ℝ) 1, |deriv (Renyi.entropy α) t| ≤ C * weight r t := by
  obtain ⟨δ,b,C,e⟩ := RenyiStrip.test hα
  obtain ⟨r, hr₀, hr₁⟩ := exists_between (lt_min e.rate (zero_lt_one' ℝ))
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨hr₀,hr₁.trans_le (min_le_right ..)⟩
  have hb := hr₁.trans_le (min_le_left ..)
  have hplus : |Real.pi-δ| < Real.pi := by
    rw [abs_of_pos (sub_pos.mpr e.narrow)]
    exact sub_lt_self _ e.width
  have hminus : |δ-Real.pi| < Real.pi := by rwa [abs_sub_comm]
  let K := C * loss |δ-Real.pi| * (∫ x, ray (b-r) x) + C * loss |Real.pi-δ| * (∫ x, ray (b-r) x)
  have hK : 0 ≤ K := by
    have hC := e.bound
    have h : 0 ≤ ∫ x, ray (b-r) x := integral_nonneg (fun x => Real.exp_nonneg _)
    unfold K loss
    positivity
  refine ⟨r,hr,K/(2*Real.pi),div_nonneg hK (by positivity),?_⟩
  intro t ht
  have a := kernel_integral_bound e (abs_of_pos e.width).le hminus ht (Ioo_subset_Icc_self hr) hb
  have b' := kernel_integral_bound e (by rw [abs_neg,abs_of_pos e.width]) hplus ht (Ioo_subset_Icc_self hr) hb
  have n := (norm_sub_le _ _).trans (add_le_add a b')
  rw [TestDerivative.formula e ht, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le] at n
  have hn : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  rw [hn, ← add_mul] at n
  change 2 * Real.pi * |deriv (Renyi.entropy α) t| ≤ K * weight r t at n
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*Real.pi)]
  simpa only [mul_comm (|deriv (Renyi.entropy α) t|)] using n

theorem entropy_derivative_continuous (α : ℝ) :
    ContinuousOn (deriv (Renyi.entropy α)) (Ioo (0:ℝ) 1) := by
  apply ContDiffOn.continuousOn_deriv_of_isOpen (n := 1) _ isOpen_Ioo le_rfl
  have hi : ContDiffOn ℝ 1 (fun t : ℝ => t) (Ioo 0 1) := by fun_prop
  by_cases h : α = 1
  · rw [show Renyi.entropy α = fun t => -(t*Real.log t) - (1-t)*Real.log (1-t) by
      funext t; simp [Renyi.entropy,h]]
    have h' : ContDiffOn ℝ 1 (fun t : ℝ => 1-t) (Ioo 0 1) := by fun_prop
    exact ((hi.mul (hi.log (fun _ t => t.1.ne'))).neg.sub
      (h'.mul (h'.log (fun _ t => (sub_pos.mpr t.2).ne'))))
  rw [show Renyi.entropy α = fun t => Real.log (t^α+(1-t)^α)/(1-α) by
    funext t; simp [Renyi.entropy,h]]
  have h' : ContDiffOn ℝ 1 (fun t : ℝ => 1-t) (Ioo 0 1) := by fun_prop
  have h'' := (hi.rpow_const_of_ne (fun _ t => t.1.ne') :
    ContDiffOn ℝ 1 (fun t : ℝ => t^α) (Ioo 0 1)).add
      (h'.rpow_const_of_ne (p := α) (fun _ t => (sub_pos.mpr t.2).ne'))
  exact (h''.log (fun t ht => (add_pos (Real.rpow_pos_of_pos ht.1 α)
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) α)).ne')).div_const _

theorem entropy_endpoint_zero {α : ℝ} (hα : 0 < α) : Renyi.entropy α 0 = 0 ∧ Renyi.entropy α 1 = 0 := by
  have h := (TraceTests.entropy hα).zero
  exact ⟨h,by simpa using (Renyi.reflect α 0).trans h⟩

theorem weight_ge_one {r t : ℝ} (hr : r ≤ 1) (ht : t ∈ Ioo (0:ℝ) 1) : 1 ≤ weight r t := by
  have hk : t*(1-t) ≤ 1 := (mul_le_of_le_one_right ht.1.le (sub_le_self _ ht.1.le)).trans ht.2.le
  exact (Real.rpow_zero _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge (ResolventWeight.both ht) hk (sub_nonpos.mpr hr))

theorem weight_ratio {u r t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    weight u t = (t*(1-t))^(u-r) * weight r t := by
  unfold weight
  rw [← Real.rpow_add (ResolventWeight.both ht)]
  congr 1; ring

end Lattice.ColdTransfer
