module

public import Dipolar.OffsetSum

/-!
# Interpolation between two fixed-offset profiles

A convex combination has exactly the mean first variation of the
rounded profile. Only the periodic fluctuation and the second-order
remainder have to be paid for.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.WindowProfile Dipolar.OddMesh Dipolar.OffsetDerivative
open Dipolar.Frequency Dipolar.OffsetTaylor
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)

namespace Dipolar.OffsetMix

def ratio (h : ℕ) := 32/width h
def penalty (q : Zone) := limit q/2*((1/64:ℝ)^2+(1/256:ℝ)^2)
def chargeError (q : Zone) := penalty q + (bound q+lip q)/4096

variable {h i : ℕ} {q : Zone} {x y s : ℝ}

theorem weight (t : 32 ≤ width h) : ratio h ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (by norm_num) (dim h).le,(div_le_iff₀ (dim _)).mpr (by simpa using t)⟩

theorem scale (h i : ℕ) :
    rounding h i = ratio h * (1/256) + (residue i-1/8)/width h := by
  have p := dim h
  unfold rounding ratio
  field_simp
  ring

theorem pointwise (u : Inside q x y) (p : s ∈ Set.Icc (0:ℝ) 1) (t : 32 ≤ width h) (i : ℕ) :
    (1-ratio h)*value q x y 0 s + ratio h*value q x y (1/256) s -
      (residue i-1/8)/width h * (G q x y).fn s - penalty q * area x y ≤
      value q x y (rounding h i) s := by
  have l : 0 ≤ limit q := by cases q <;> norm_num [limit]
  have a := area_nn x y
  have k := small h i t
  have z := le_of_abs_le (remainder u p k)
  have v : rounding h i ^ 2 ≤ (1/64:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) k 2
  have e := z.trans (mul_le_mul_of_nonneg_left v (by positivity))
  have j := (abs_le.mp (remainder u p (d:=1/256) (by norm_num))).1
  obtain ⟨b,c⟩ := weight t
  have w := mul_le_mul_of_nonneg_left j b
  have g := mul_le_mul_of_nonneg_right c
    (show 0 ≤ limit q * area x y / 2 * (1/256:ℝ)^2 by positivity)
  unfold value penalty
  linarith only [e,w,g,congrArg ((G q x y).fn s * ·) (scale h i)]

theorem average (u : Inside q x y) (t : 32 ≤ width h) :
    (1-ratio h)*mean h (value q x y 0) + ratio h*mean h (value q x y (1/256)) -
      chargeError q*area x y ≤ test q x y h := by
  have z := OffsetSum.contribution u t
  have p : 0 ≤ penalty q := by cases q <;> norm_num [penalty,limit]
  have a : (h:ℝ) ≤ width h := by unfold width;linarith
  have g : (h:ℝ) * (penalty q*area x y) /width h ≤ penalty q*area x y := by
    rw [div_le_iff₀ (dim h),mul_comm (penalty _ * _)]
    exact mul_le_mul_of_nonneg_right a (mul_nonneg p (area_nn _ _))
  have k := sum_le_sum (s:=range h) (fun i e =>
    pointwise u (s:=site h i) ⟨(valid e).1.le,(valid e).2⟩ t i)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_const,card_range,nsmul_eq_mul] at k
  unfold test
  refine le_trans ?_ (div_le_div_of_nonneg_right k (dim h).le)
  rw [sub_div,sub_div,add_div,mul_div_assoc,mul_div_assoc]
  unfold chargeError mean sample
  linarith only [z,g]

def target : Zone → ℝ
  | .near => 447/100000
  | .side => 3/3125
  | .high => 1/500

def reserve : Zone → ℝ
  | .near => 193/100000
  | .side => 19/50000
  | .high => 1/1000

def Reference (q : Zone) (x y : ℝ) :=
  ∀ d : ℝ, d = 0 ∨ d = 1/256 → target q*area x y ≤ mean 96 (value q x y d)

theorem budget (q : Zone) : reserve q ≤ target q - ProfileMesh.error q - chargeError q := by
  cases q <;> norm_num [reserve,target,ProfileMesh.error,chargeError,penalty,bound,lip,limit]

theorem transfer (u : Inside q x y) (t : 32 ≤ width h) (r : Reference q x y) :
    reserve q*area x y ≤ test q x y h := by
  have k (d : ℝ) (e : d = 0 ∨ d = 1/256) :
      (target q - ProfileMesh.error q)*area x y ≤ mean h (value q x y d) := by
    have j : d ∈ Set.Icc (0:ℝ) (1/256) := by rcases e with rfl|rfl <;> norm_num
    linarith only [r d e,(abs_le.mp (ProfileMesh.uniform u j t)).1]
  have a := mul_le_mul_of_nonneg_left (k _ (.inl rfl)) (sub_nonneg.mpr (weight t).2)
  have b := mul_le_mul_of_nonneg_left (k _ (.inr rfl)) (weight t).1
  exact le_trans (by linarith only [a,b,mul_le_mul_of_nonneg_right (budget q) (area_nn x y)])
    (average u t)

end Dipolar.OffsetMix
