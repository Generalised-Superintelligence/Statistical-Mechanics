module

public import Dipolar.WeightTails

/-!
# Odd moments of the signed tails

Only the small endpoint A needs rounding. Increasing it to (4L−1)/3
gives simultaneous lower bounds for all odd moments used below.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.WeightTails Dipolar.HermiteWeights

namespace Dipolar.TailMoments

def moment (h L k : ℕ) := contrast h L (fun i => (i : ℝ)^k)
def bare (h L k : ℕ) :=
  total (h+L) (fun i => (i : ℝ)^k) - total h (fun i => (i : ℝ)^k) -
    total (A h L) (fun i => (i : ℝ)^k) - total (B h L) (fun i => (i : ℝ)^k)

def v (x : ℝ) := x*(x+1)
def s₁ (x : ℝ) := v x/2
def s₃ (x : ℝ) := (v x)^2/4
def s₅ (x : ℝ) := (v x)^2*(2*v x-1)/12
def s₇ (x : ℝ) := (v x)^2*(3*(v x)^2-4*v x+2)/24

def bound (s : ℝ → ℝ) (h l b : ℝ) :=
  s (h+l) - s h + 2*s l + 2*s (l-1) - s ((4*l-1)/3) - s b

def width (h : ℝ) := h+1/2

def blend (m a b c d : ℝ) := 435*m^6*a + 300*m^4*b + 140*m^2*c + 50*d

def Q (h l b : ℝ) := s₃ (h+l) - s₃ h - s₃ ((4*l-1)/3) - s₃ b
def R (h l b : ℝ) := bound s₁ h l b + bound s₃ h l b
def T (h l b : ℝ) := blend (width h) (bound s₁ h l b) (bound s₃ h l b)
  (bound s₅ h l b) (bound s₇ h l b)

theorem total_succ (n : ℕ) (f : ℕ → ℝ) : total (n+1) f = total n f + f (n+1) := by
  unfold total short
  exact sum_Ico_succ_top (by omega : 1 ≤ n+1) _

variable {h L : ℕ} {x y : ℝ}

theorem cut_le (w : 1 ≤ L) (h : ℕ) : (A h L : ℝ) ≤ (4*L-1)/3 := by
  have g : 3 * A h L + 1 ≤ 4*L := by unfold A cut;omega
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<3)]
  have u : 3 * (A h L:ℝ) + 1 ≤ 4*L := by exact_mod_cast g
  linarith

theorem cut_pos (w : 1 ≤ L) (l : L ≤ h) : (1 : ℝ) ≤ A h L := by
  exact_mod_cast (show 1 ≤ A h L by unfold A cut;omega)

theorem pair (a : 1 ≤ x) (b : x ≤ y) : 2 ≤ v x ∧ v x ≤ v y := by
  unfold v
  constructor <;> nlinarith

theorem small_bound {s : ℝ → ℝ} {k : ℕ}
    (e : ∀ n, total n (fun i => (i:ℝ)^k) = s n)
    (m : ∀ {x y}, 1 ≤ x → x ≤ y → s x ≤ s y)
    (w : 1 ≤ L) (l : L ≤ h) : bound s h L (B h L) ≤ moment h L k := by
  have z := m (cut_pos w l) (cut_le w h)
  unfold bound moment contrast
  simp only [e,Nat.cast_add,Nat.cast_sub w,Nat.cast_one]
  linarith

theorem sum₁ (n : ℕ) : total n (fun i => (i:ℝ)^1) = s₁ n := by
  induction n with
  | zero => simp [total,short,s₁,v]
  | succ n ih =>
    rw [total_succ,ih,Nat.cast_succ]
    unfold s₁ v
    ring

theorem mono₁ (u : 1 ≤ x) (e : x ≤ y) : s₁ x ≤ s₁ y := by
  obtain ⟨a,b⟩ := pair u e
  unfold s₁
  exact div_le_div_of_nonneg_right b (by norm_num)

theorem lower₁ (w : 1 ≤ L) (l : L ≤ h) :
    bound s₁ h L (B h L) ≤ moment h L 1 :=
  small_bound sum₁ mono₁ w l

theorem sum₃ (n : ℕ) : total n (fun i => (i:ℝ)^3) = s₃ n := by
  induction n with
  | zero => simp [total,short,s₃,v]
  | succ n ih =>
    rw [total_succ,ih,Nat.cast_succ]
    unfold s₃ v
    ring

theorem mono₃ (u : 1 ≤ x) (e : x ≤ y) : s₃ x ≤ s₃ y := by
  obtain ⟨a,b⟩ := pair u e
  unfold s₃
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) b 2) (by norm_num)

theorem lower₃ (w : 1 ≤ L) (l : L ≤ h) :
    bound s₃ h L (B h L) ≤ moment h L 3 :=
  small_bound sum₃ mono₃ w l

theorem sum₅ (n : ℕ) : total n (fun i => (i:ℝ)^5) = s₅ n := by
  induction n with
  | zero => simp [total,short,s₅,v]
  | succ n ih =>
    rw [total_succ,ih,Nat.cast_succ]
    unfold s₅ v
    ring

theorem mono₅ (u : 1 ≤ x) (e : x ≤ y) : s₅ x ≤ s₅ y := by
  obtain ⟨a,b⟩ := pair u e
  unfold s₅
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) b 2) (by linarith)
    (by linarith) (by positivity)

theorem lower₅ (w : 1 ≤ L) (l : L ≤ h) :
    bound s₅ h L (B h L) ≤ moment h L 5 :=
  small_bound sum₅ mono₅ w l

theorem sum₇ (n : ℕ) : total n (fun i => (i:ℝ)^7) = s₇ n := by
  induction n with
  | zero => simp [total,short,s₇,v]
  | succ n ih =>
    rw [total_succ,ih,Nat.cast_succ]
    unfold s₇ v
    ring

theorem mono₇ (u : 1 ≤ x) (e : x ≤ y) : s₇ x ≤ s₇ y := by
  obtain ⟨a,b⟩ := pair u e
  unfold s₇
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) b 2)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)])
    (by nlinarith [sq_nonneg (v x - 1)]) (by positivity)

theorem lower₇ (w : 1 ≤ L) (l : L ≤ h) :
    bound s₇ h L (B h L) ≤ moment h L 7 :=
  small_bound sum₇ mono₇ w l

theorem lowerQ (w : 1 ≤ L) (l : L ≤ h) : Q h L (B h L) ≤ bare h L 3 := by
  have u := mono₃ (cut_pos w l) (cut_le w h)
  unfold Q bare
  simp only [sum₃,Nat.cast_add]
  linarith

theorem lowerR (w : 1 ≤ L) (l : L ≤ h) :
    R h L (B h L) ≤ moment h L 1 + moment h L 3 := add_le_add (lower₁ w l) (lower₃ w l)

theorem lowerT (w : 1 ≤ L) (l : L ≤ h) : T h L (B h L) ≤
    blend (width h) (moment h L 1) (moment h L 3) (moment h L 5) (moment h L 7) := by
  unfold T blend
  gcongr
  · exact lower₁ w l
  · exact lower₃ w l
  · exact lower₅ w l
  · exact lower₇ w l

end Dipolar.TailMoments
