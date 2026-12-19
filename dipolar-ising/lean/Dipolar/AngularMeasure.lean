module

public import Dipolar.AngularRounding

/-!
# Rational lower bounds on the Gaussian mixing density
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SecondPolynomial (X)
open Dipolar.AngularTable
open Dipolar.AngularRounding
namespace Dipolar.AngularMeasure

def cutoff (j : ℕ) := -log ((j:ℝ)/N)
def offset (j : ℕ) := ((N:ℝ)-j)/(N+j)

variable {j : ℕ} {s : ℝ}

theorem log_bound (p : 0 < j) (h : j ≤ N) :
    2*(offset j + offset j^3 / 3) ≤ cutoff j := by
  have n := mesh
  have a : 0 < (j:ℝ) := by exact_mod_cast p
  have b : (j:ℝ) ≤ N := by exact_mod_cast h
  have c : 0 ≤ offset j := div_nonneg (sub_nonneg.mpr b) (by positivity)
  have d : offset j < 1 := (div_lt_one (by positivity : 0 < (N:ℝ)+j)).mpr (by linarith)
  have e := Real.sum_range_le_log_div c d 2
  have k : (1+offset j)/(1-offset j) = ((j:ℝ)/N)⁻¹ := by
    rw [div_eq_iff (by linarith : 1-offset j ≠ 0)]
    unfold offset
    field_simp
    ring
  rw [k,log_inv,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero] at e
  norm_num at e
  unfold cutoff
  linarith only [e]

theorem integer (a b : ℕ) :
    (Nat.sqrt (a/b)*Nat.sqrt (a/b) * b:ℕ) ≤ a :=
  (Nat.mul_le_mul_right b (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)

theorem squared (h : j ≤ N) : ((root j:ℝ)/S)^2 * (22/7) ≤
    2*(offset j+offset j^3/3) := by
  have r : root j*root j*(33*(N+j)^3) ≤
      7*(N-j)*(3*(N+j)*(N+j)+(N-j)*(N-j))*S*S := integer _ _
  have e : (root j:ℝ)*root j*(33*((N:ℝ)+j)^3) ≤
      7*((N:ℝ)-j)*(3*((N:ℝ)+j)*(N+j)+(N-j)*(N-j))*S*S := by
    have q := Nat.cast_le (α := ℝ) |>.mpr r
    push_cast [Nat.cast_sub h] at q
    exact q
  have n := mesh
  have b := size
  unfold offset
  field_simp
  linarith only [e]

theorem bound (p : 0 < j) (h : j ≤ N) (a : cutoff j ≤ s) :
    2*((root j:ℝ)/S) ≤ PlaneKernel.density s := by
  have r : ((root j:ℝ)/S)^2 * π ≤ s :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_d4] : π ≤ 22/7)
      (sq_nonneg _)).trans ((squared h).trans ((log_bound p h).trans a))
  rw [PlaneKernel.density,show (3:ℝ)/2-1 = 1/2 by norm_num,← sqrt_eq_rpow,
    le_div_iff₀ PlaneKernel.gamma_bounds.1,PlaneKernel.gamma,show (3:ℝ)/2=1/2+1 by norm_num,
    Gamma_add_one (by norm_num),Gamma_one_half_eq]
  have k := Real.le_sqrt_of_sq_le (show ((root j:ℝ)/S*√π)^2 ≤ s by
    rw [mul_pow,Real.sq_sqrt pi_pos.le]; exact r)
  linarith only [k]

theorem frac_pos (p : 0 < j) : 0 < (j:ℝ)/N := by have := mesh;positivity

theorem frac_lt (h : j < N) : (j:ℝ)/N < 1 :=
  (div_lt_one mesh).mpr (by exact_mod_cast h)

theorem cutoff_pos (p : 0 < j) (h : j < N) : 0 < cutoff j :=
  neg_pos.mpr (log_neg (frac_pos p) (frac_lt h))

theorem reverse {i : ℕ} (p : 0 < i) (a : i ≤ j) : cutoff j ≤ cutoff i :=
  neg_le_neg (log_le_log (frac_pos p) (div_le_div_of_nonneg_right (by exact_mod_cast a) mesh.le))

theorem width (p : 0 < j) :
    1 / ((j:ℝ)+1) ≤ cutoff j - cutoff (j+1) := by
  have a : 0 < (j:ℝ) := by exact_mod_cast p
  have n := mesh
  have b := log_le_sub_one_of_pos (by positivity : 0 < (j:ℝ)/(j+1))
  rw [log_div a.ne' (by positivity)] at b
  have c : (j:ℝ)/(j+1)-1 = - (1 / ((j:ℝ)+1)) := by field_simp;ring
  rw [c] at b
  unfold cutoff
  rw [Nat.cast_add,Nat.cast_one,log_div a.ne' n.ne',log_div (by positivity) n.ne']
  linarith only [b]

theorem endpoints (p : 0 < j) (h : j+1 < N)
    (m : s ∈ Set.Ioc (cutoff (j+1)) (cutoff j)) :
    0 < s ∧ (j:ℝ)/N ≤ exp (-s) ∧ exp (-s) ≤ ((j+1:ℕ):ℝ)/N := by
  have a := m.1
  have b := m.2
  refine ⟨(cutoff_pos (by omega) h).trans a,?_,?_⟩
  · have u : log ((j:ℝ)/N) ≤ -s := by unfold cutoff at b;linarith
    simpa [exp_log (frac_pos p)] using exp_le_exp.mpr u
  · have u : -s ≤ log (((j+1:ℕ):ℝ)/N) := by unfold cutoff at a;linarith
    have e := exp_le_exp.mpr u
    rwa [exp_log (frac_pos (by omega : 0 < j+1))] at e

end Dipolar.AngularMeasure
