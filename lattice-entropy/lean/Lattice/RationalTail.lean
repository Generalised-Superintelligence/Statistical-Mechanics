module

public import Lattice.RationalCenter

/-!
# A dyadic product for the two energy tails
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real Finset
open Lattice.FlowLogistic (p p_le_one p_nonneg)
namespace Lattice.RationalTail

def product (n : ℕ) (x : ℝ) := ∏ j ∈ range (n+1), (x-2^j)^2
def side (n : ℕ) (x : ℝ) := product n x ^ n
def step (n : ℕ) (x : ℝ) := side n x / (side n x + side n (-x))

variable {n : ℕ} {x y : ℝ}

theorem product_nn (n : ℕ) (x : ℝ) : 0 ≤ product n x :=
  prod_nonneg (fun _ _ => sq_nonneg _)

theorem side_nn (n : ℕ) (x : ℝ) : 0 ≤ side n x :=
  pow_nonneg (product_nn ..) _

theorem side_pos (n : ℕ) (h : x ≤ 0) : 0 < side n x := by
  refine pow_pos (Finset.prod_pos fun j _ => sq_pos_of_ne_zero ?_) _
  exact (sub_neg.mpr (h.trans_lt (by positivity))).ne

theorem denominator (n : ℕ) (x : ℝ) : 0 < side n x + side n (-x) := by
  rcases le_total x 0 with h|h
  · exact add_pos_of_pos_of_nonneg (side_pos n h) (side_nn ..)
  · exact add_pos_of_nonneg_of_pos (side_nn ..) (side_pos n (neg_nonpos.mpr h))

theorem step_unit (n : ℕ) (x : ℝ) : step n x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (side_nn ..) (denominator ..).le,
    (div_le_one (denominator ..)).mpr (le_add_of_nonneg_right (side_nn ..))⟩

theorem step_neg (n : ℕ) (x : ℝ) : step n (-x) = 1-step n x := by
  have h := (denominator n x).ne'
  rw [step,step,neg_neg,add_comm (side n (-x))]
  field_simp
  ring

theorem weak (hx : 0 ≤ x) (hy : 0 ≤ y) : (x-y)^2 ≤ (-x-y)^2 := by
  nlinarith [mul_nonneg hx hy]

theorem strong (hy : 0 ≤ y) (h : y ≤ x) (u : x ≤ 2*y) : 2*(x-y)^2 ≤ (-x-y)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h),mul_nonneg hy (sub_nonneg.mpr h)]

theorem dyadic (h : 1 ≤ x) (u : x ≤ 2^n) : 2*product n x ≤ product n (-x) := by
  induction n with
  | zero =>
    simp only [product,Nat.zero_add,prod_range_one,pow_zero] at *
    exact strong zero_le_one h (by linarith)
  | succ n ih =>
    rw [show product (n+1) x = product n x*(x-2^(n+1))^2 by
      unfold product;rw [prod_range_succ]]
    rw [show product (n+1) (-x) = product n (-x)*(-x-2^(n+1))^2 by
      unfold product;rw [prod_range_succ]]
    -- The last added factor also works when its root is above x.
    by_cases t : x ≤ 2^n
    · rw [← mul_assoc]
      exact mul_le_mul (ih t) (weak (by linarith) (by positivity))
        (sq_nonneg _) (product_nn ..)
    · have b : product n x ≤ product n (-x) :=
        Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => weak (by linarith) (by positivity))
      have k : 2*(x-2^(n+1))^2 ≤ (-x-2^(n+1))^2 := by
        have g := strong (by linarith : 0 ≤ x) u
          (show (2:ℝ)^(n+1) ≤ 2*x by rw [pow_succ];linarith)
        linarith
      rw [mul_left_comm]
      exact mul_le_mul b k (by positivity) (product_nn ..)

theorem step_small (h : 1 ≤ x) (u : x ≤ 2^n) : step n x ≤ 1/2^n := by
  rw [step,div_le_div_iff₀ (denominator ..) (by positivity),one_mul,mul_comm,side,← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (product_nn n x))
    (dyadic h u) n).trans (le_add_of_nonneg_left (side_nn ..))

theorem p_neg (x : ℝ) : p (-x) = 1-p x := by
  rw [p,p,exp_neg]
  field_simp
  ring

theorem p_small (h : (n:ℝ) ≤ x) : p x ≤ 1/2^n := by
  have k := Real.add_one_le_exp 1
  have h' : (2:ℝ)^n ≤ exp x := calc
    _ ≤ exp 1 ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ ≤ _ := by rw [← exp_nat_mul,mul_one];exact exp_le_exp.mpr h
  exact one_div_le_one_div_of_le (by positivity) (h'.trans (le_add_of_nonneg_left zero_le_one))

theorem step_bound (hn : 1 ≤ n) (h : (n:ℝ) ≤ |x|) (u : |x| ≤ 2^n) :
    |step n x-p x| ≤ 1/2^n := by
  have b : (1:ℝ) ≤ n := by exact_mod_cast hn
  have le := step_small (b.trans h) u
  have sm := p_small h
  have g := (step_unit n |x|).1
  have a := p_nonneg |x|
  have abs : |step n (|x|)-p (|x|)| ≤ 1/2^n := abs_le.mpr ⟨by linarith,by linarith⟩
  rcases le_total 0 x with hx|hx
  · rwa [abs_of_nonneg hx] at abs
  rw [abs_of_nonpos hx,step_neg,p_neg,show 1-step n x-(1-p x) = -(step n x-p x) by ring,
    abs_neg] at abs
  exact abs

#print axioms step_bound

end Lattice.RationalTail
