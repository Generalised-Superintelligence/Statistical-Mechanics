module

public import Dipolar.HeatBase

/-!
# Each additional shell pays for the growth of the critical energy
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel
open Dipolar.HeatBalance (time)
open Dipolar.HeatCoefficients (square weight discount)
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)
open scoped Classical
open Dipolar.HeatScheme (gain cost)
open Dipolar.ExactPowers (scale power down)
namespace Dipolar.HeatShell

variable {h n i j N : ℕ} {T : ℝ}

theorem radial (p : 0 < i) (l : i ≤ n) (r : j ≤ n) :
    7/10 / (n:ℝ)^3 ≤ 2*interaction (i,j) := by
  have e : 0 < (n:ℝ) := by exact_mod_cast p.trans_le l
  have t : radiusSq (i,j) ≤ 2 * (n:ℝ)^2 := by
    simp only [radiusSq,Int.cast_natCast]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) i) (by exact_mod_cast l : (i:ℝ) ≤ n) 2,
      pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) (by exact_mod_cast r : (j:ℝ) ≤ n) 2]
  have a : 0 < radiusSq (i,j) := radius_pos (by simp [p.ne'])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos a t
    (by norm_num : -(3/2:ℝ) ≤ 0)) (by norm_num : (0:ℝ) ≤ 2))
  rw [GaussianMoment.value (by positivity),Real.sqrt_mul (by norm_num),Real.sqrt_sq e.le]
  field_simp
  have u := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg 2]

theorem discount_le (p : 0 < n) (e : 8*n ≤ h) :
    discount (time 5 h) ≤ 4/10 / (n:ℝ)^3 := by
  have t : (16:ℝ)*n ≤ 2*h+1 := by exact_mod_cast (by omega : 16*n ≤ 2*h+1)
  rw [HeatBase.discount_eq]
  apply le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by positivity) t 3))
  field_simp
  norm_num

theorem point (p : 0 < i) (l : i ≤ n) (e : 8*n ≤ h) :
    6/5 / (n:ℝ)^2 * i ≤ cost (time 5 h) i n := by
  have g := p.trans_le l
  have z : 3/10 / (n:ℝ)^3 ≤ weight (time 5 h) i n := by
    refine le_trans ?_ (le_max_right ..)
    have x := radial p l (le_refl n)
    have y := discount_le g e
    simp only [div_eq_mul_inv] at x y ⊢
    linarith only [x,y]
  rw [cost]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ 4*i*n))
  field_simp
  ring

def row (h n N : ℕ) := ∑ i ∈ range N, cost (time 5 h) (i+1) n

theorem row_le (l : N ≤ n) (e : 8*n ≤ h) :
    6/5 / (n:ℝ)^2 * (N*(N+1:ℝ)/2) ≤ row h n N := by
  rw [← LayerCrossing.first,LayerCrossing.initial,mul_sum]
  exact sum_le_sum fun i u => point (Nat.succ_pos _) (by have := mem_range.mp u;omega) e

theorem grow (e : 8*(n+1) ≤ h) :
    gain (time 5 h) n + 6/5 ≤ gain (time 5 h) (n+1) := by
  have d (i j : ℕ) : cost (time 5 h) i j = cost (time 5 h) j i := by
    rw [cost,cost,weight,weight,PlaneKernel.swap]
    ring
  have v : gain (time 5 h) (n+1) =
      (gain (time 5 h) n + row h (n+1) n) + row h (n+1) (n+1) := by
    rw [gain,sum_range_succ]
    congr 1
    simp_rw [sum_range_succ,sum_add_distrib]
    unfold gain row
    congr 1
    exact sum_congr rfl fun i _ => d _ _
  rw [v,add_assoc]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_)
    (add_le_add (row_le (Nat.le_succ n) e) (row_le le_rfl e)))
  push_cast
  field_simp
  ring

theorem advance (a : 68 ≤ h) (l : 11 ≤ n) (r : 8*n ≤ h) :
    38 + 6/5 * ((n:ℝ)-11) ≤ gain (time 5 h) n := by
  induction n, l using Nat.le_induction with
  | base => simpa using HeatBase.second a
  | succ n _ ih =>
    specialize ih (by omega)
    rw [Nat.cast_succ]
    linarith only [ih,grow r]

end Dipolar.HeatShell
