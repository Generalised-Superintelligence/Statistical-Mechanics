module

public import Dipolar.FilterMoments

/-!
# Two arithmetic constraints on neighbour averages

The signed average has five possible values. Also 8W is an integer.
The latter fact converts the quartic Fourier remainder into a term
linear in the absolute magnetization, without a small-field limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open Dipolar.Neighbours Dipolar.FilterMoments Dipolar.Stationary
open Dipolar.Corners (east north)
open Dipolar.PlaneKernel (Site)
namespace Dipolar.DiscreteSpins

def clip (r : ℝ) := min (1/2) (max 0 r)

theorem sign (a : Site) (x : Config) : spin a x = 1 ∨ spin a x = -1 := by
  unfold spin; split <;> simp

theorem signed (x : Config) : n x = -1 ∨ n x = -(1/2) ∨ n x = 0 ∨ n x = 1/2 ∨ n x = 1 := by
  simp only [n,localQ,Q,spin_shift,zero_add]
  rcases sign 0 x with a|a <;> rcases sign east x with b|b <;>
    rcases sign (-east) x with c|c <;> rcases sign north x with d|d <;>
    rcases sign (-north) x with e|e <;> rw [a,b,c,d,e] <;> norm_num

theorem bounds (x : Config) : |n x - clip (n x)| ≤ mismatch x ∧ -n x ≤ mismatch x ∧
    n x - 1/2 ≤ mismatch x ∧ 0 ≤ mismatch x := by
  rcases signed x with h|h|h|h|h <;>
    norm_num [mismatch,FirstSquare.parity,clip,h,min_def,max_def,abs_of_nonpos,abs_of_nonneg]

theorem half_integer (x : Config) : ∃ j : ℤ, 2 * localQ x = (j:ℝ) := by
  have u : ∃ j : ℤ, 2 * n x = (j:ℝ) := by
    rcases signed x with h|h|h|h|h
    · exact ⟨-2,by norm_num [h]⟩
    · exact ⟨-1,by norm_num [h]⟩
    · exact ⟨0,by norm_num [h]⟩
    · exact ⟨1,by norm_num [h]⟩
    · exact ⟨2,by norm_num [h]⟩
  obtain ⟨j,hj⟩ := u
  rw [← field_point,← mul_assoc,hj]
  rcases sign 0 x with h|h
  · exact ⟨j,by rw [h,mul_one]⟩
  · exact ⟨-j,by rw [h,Int.cast_neg,mul_neg_one]⟩

theorem grid (x : Config) : ∃ j : ℤ, 8 * W x = (j:ℝ) := by
  obtain ⟨a,ha⟩ := half_integer (shift east x)
  obtain ⟨b,hb⟩ := half_integer (shift (-east) x)
  obtain ⟨c,hc⟩ := half_integer (shift north x)
  obtain ⟨d,hd⟩ := half_integer (shift (-north) x)
  obtain ⟨e,he⟩ := half_integer x
  refine ⟨a+b+c+d-2*e,?_⟩
  rw [W,Q]
  push_cast
  linarith only [ha,hb,hc,hd,he]

theorem charge (x : Config) : |W x| ≤ 8 * W x ^ 2 := by
  obtain ⟨j,e⟩ := grid x
  by_cases z : j = 0
  · have a : W x = 0 := by rw [z,Int.cast_zero] at e; linarith
    simp [a]
  have h : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |j| by have := abs_pos.mpr z; omega)
  rw [← e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)] at h
  nlinarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (W x)),sq_abs (W x)]

variable {μ : Measure Config} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem translate (inv : Invariant μ) (f : Config → ℝ) (a : Site) :
    (∫ x, f (shift a x) ∂μ) = ∫ x, f x ∂μ := (inv a).integral_comp' f

theorem average (inv : Invariant μ) {f : Config → ℝ} (h : Continuous f) :
    (∫ x, Q f x ∂μ) = ∫ x, f x ∂μ := by
  unfold Q
  rw [integral_div,Corners.add,Corners.add,Corners.add,translate inv,translate inv,
    translate inv,translate inv] <;> first | ring1 | fun_prop

theorem mean (inv : Invariant μ) : (∫ x, W x ∂μ) = magnetization μ / 2 := by
  unfold W
  rw [integral_sub (Corners.integrable (contQ contLocal))
    ((Corners.integrable contLocal).const_mul _),average inv contLocal,integral_const_mul,
    localQ,average inv (Corners.continuous_spin _),magnetization]
  ring

theorem field (inv : Invariant μ) : |magnetization μ| ≤ 16 * ∫ x, W x ^ 2 ∂μ := by
  have a : |∫ x, W x ∂μ| ≤ ∫ x, |W x| ∂μ := abs_integral_le_integral_abs
  rw [mean inv,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  have e : (∫ x, |W x| ∂μ) ≤ 8 * ∫ x, W x ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (Corners.integrable (by fun_prop)) (Corners.integrable (by fun_prop)) charge
  linarith only [a,e]

end Dipolar.DiscreteSpins
