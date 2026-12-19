module

public import Dipolar.MiddleShift
public import Dipolar.ExactPowers

/-!
# Integer lower bounds on the retained weights
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Set (Ioi)
open Dipolar.PlaneKernel (interaction radiusSq density)
open Dipolar.HeatCoefficients (radial exactWeight)
open Dipolar.MiddleShift (tail norm norm_sq)
open Dipolar.ExactPowers (scale)
namespace Dipolar.MiddleRates

def root (a b r : ℕ) :=
  Nat.sqrt ((100*b+127*a*r)*scale^2/(100*b*r^3))

def rate (a b r : ℕ) := root a b r * (64*b-a*r)^64 / (64*b)^64

variable {a b r i j : ℕ} {T R : ℝ}

theorem pi : 127/100 ≤ 4/Real.pi := by
  rw [le_div_iff₀ Real.pi_pos]
  linarith only [Real.pi_lt_d4]

theorem length (p : 0 ≤ T) (d : 0 < R) :
    1 + 127/100*T*R ≤ R^3 * norm (R^(-(3/2:ℝ))) (tail T R) ^ 2 := by
  have h : (R^(-(3/2:ℝ)))^2 = (R^3)⁻¹ := by
    rw [← Real.rpow_mul_natCast d.le,show -(3/2:ℝ)*↑(2:ℕ) = -↑(3:ℕ) by norm_num,
      Real.rpow_neg d.le,Real.rpow_natCast]
  rw [norm_sq,h,tail,div_pow,div_pow,mul_pow,Real.sq_sqrt p,Real.sq_sqrt Real.pi_pos.le]
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right pi p) d.le) 1) ?_
  exact le_of_eq (by have := Real.pi_pos;field_simp;ring)

theorem root_bound (p : 0 < r) (d : 0 < b) (a : ℕ) :
    (root a b r:ℝ) ≤ (scale:ℝ) * norm ((r:ℝ)^(-(3/2:ℝ))) (tail (a/b) r) := by
  have v := Nat.le_sqrt'.mp (le_refl (root a b r))
  have z := (Nat.mul_le_mul_right (100*b*r^3) v).trans (Nat.div_mul_le_self _ _)
  have g : (root a b r:ℝ)^2 * (100*b*(r:ℝ)^3) ≤ (100*b+127*(a:ℝ)*r)*scale^2 := by
    exact_mod_cast z
  have e := length (show 0 ≤ (a:ℝ)/b by positivity) (show (0:ℝ)<r by exact_mod_cast p)
  apply le_of_sq_le_sq _ (by unfold MiddleShift.norm;positivity)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<100*b*(r:ℝ)^3)
  field_simp at e
  linarith only [g,mul_le_mul_of_nonneg_left e (sq_nonneg (scale:ℝ))]

theorem decay (d : 0 < b) (a r : ℕ) :
    (↑(64*b-a*r:ℕ):ℝ)^64 ≤ exp (-((r:ℝ)*(a/b))) * (64*(b:ℝ))^64 := by
  have u : (0:ℝ) < 64*b := by positivity
  rw [← div_le_iff₀ (pow_pos u _),← div_pow]
  by_cases e : 64*b ≤ a*r
  · rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero,zero_div,zero_pow (by decide : 64 ≠ 0)]
    exact (exp_pos _).le
  rw [Nat.cast_sub (by omega)]
  push_cast
  let x := -((r:ℝ)*(a/b))/64
  have z : -((r:ℝ)*(a/b)) = ↑(64:ℕ)*x := by unfold x;norm_num;ring
  rw [z,exp_nat_mul]
  have y : (a:ℝ)*r ≤ 64*b := by exact_mod_cast le_of_not_ge e
  exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr y) u.le)
    (le_trans (by unfold x;field_simp;linarith) (Real.add_one_le_exp x)) _

theorem bounded (p : 0 < r) (d : 0 < b) (a : ℕ) :
    (rate a b r:ℝ) ≤ (scale:ℝ) * exp (-((r:ℝ)*(a/b))) *
      norm ((r:ℝ)^(-(3/2:ℝ))) (tail (a/b) r) := by
  have g : (rate a b r:ℝ) * (64*(b:ℝ))^64 ≤
      (root a b r:ℝ) * (↑(64*b-a*r:ℕ):ℝ)^64 := by
    exact_mod_cast Nat.div_mul_le_self (root a b r * (64*b-a*r)^64) ((64*b)^64)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (64*(b:ℝ))^64)
  refine g.trans ((mul_le_mul (root_bound p d a) (decay d a r) (by positivity)
    (by unfold MiddleShift.norm;positivity)).trans ?_)
  exact le_of_eq (by ring)

theorem point (p : 0 < i) (d : 0 < b) (a j : ℕ) :
    2 * (rate a b (i^2+j^2):ℝ) ≤ (scale:ℝ) * exactWeight (a/b) i j := by
  have g := mul_le_mul_of_nonneg_left (MiddleShift.bound
    (show (0:ℝ) ≤ a/b by positivity) p j) (Nat.cast_nonneg (α:=ℝ) scale)
  refine le_trans ?_ g
  unfold interaction
  rw [show radiusSq (i,j) = (↑(i^2+j^2:ℕ):ℝ) by simp [radiusSq]]
  linarith only [bounded (by positivity : 0 < i^2+j^2) d a]

def gain (a b n : ℕ) :=
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
    8*(i+1)*(j+1)*rate a b ((i+1)^2+(j+1)^2)

theorem first : 253*scale ≤ 10*gain 49 2500 10 := by decide +kernel
theorem second : 259*scale ≤ 10*gain 49 2500 12 := by decide +kernel
theorem third : 292*scale ≤ 10*gain 1 64 12 := by decide +kernel

end Dipolar.MiddleRates
