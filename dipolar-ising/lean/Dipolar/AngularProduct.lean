module

public import Dipolar.GaussianTheta

/-!
# Moving to an edge of the Fourier square

At fixed sum of the two cosine coordinates the product of each pair
of Jacobi factors is affine in their product. Keeping the slope from
the first pair gives a quantitative inequality at all truncations.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta
namespace Dipolar.AngularProduct

def coord (x : ℝ) := (1 + cos x)/2
def gap (x y u v : ℝ) := coord x * coord y - coord u * coord v

theorem range (x : ℝ) : 0 ≤ coord x ∧ coord x ≤ 1 := by
  unfold coord
  constructor <;> linarith [neg_one_le_cos x,cos_le_one x]

variable {q x y u v : ℝ}

theorem slope (eq : coord x + coord y = coord u + coord v) (r : ℝ) :
    multiplier r x * multiplier r y - multiplier r u * multiplier r v =
      16 * r^2 * gap x y u v := by
  unfold multiplier gap coord at *
  linear_combination 4*r*(1-r)^2 * eq

theorem pair_lower (p : 0 ≤ q) (x y : ℝ) :
    (1-q)^4 ≤ multiplier q x * multiplier q y := by
  have h (a : ℝ) : (1-q)^2 ≤ multiplier q a := by
    unfold multiplier
    linarith only [mul_nonneg p (sub_nonneg.mpr (neg_one_le_cos a))]
  rw [show (1-q)^4 = (1-q)^2 * (1-q)^2 by ring]
  exact mul_le_mul (h _) (h _) (sq_nonneg _) ((sq_nonneg _).trans (h _))

theorem finite_comparison {w : ℝ} (l : ∀ r : ℝ, 0 < r → multiplier r w ^ 2 ≤ multiplier r x * multiplier r y)
    (m : 0 < multiplier q w) (p : 0 < q) (lt : q < 1) (eq : coord x + coord y = coord u + coord v)
    (h : 0 ≤ gap x y u v) (n : ℕ) :
    16*q^2 * gap x y u v * raw q (n+1) w ^ 2 ≤
    multiplier q w ^ 2 * (raw q (n+1) x * raw q (n+1) y - raw q (n+1) u * raw q (n+1) v) := by
  induction n with
  | zero =>
    simp only [product_step p lt,raw_zero,mul_one,show factor q 0 = q by simp [factor]]
    rw [slope eq]
    exact le_of_eq (by ring)
  | succ n ih =>
    let r := factor q (n+1)
    have hr : 0 < r := factor_pos p _
    have a (w : ℝ) : 0 ≤ raw q (n+1) w :=
      (finite_minimum p lt _ w).1.trans (finite_minimum p lt _ w).2
    have e : 0 ≤ raw q (n+1) x * raw q (n+1) y - raw q (n+1) u * raw q (n+1) v :=
      nonneg_of_mul_nonneg_right (le_trans (by positivity) ih) (by positivity)
    have g := mul_nonneg (sub_nonneg.mpr (l r hr)) e
    have b := mul_nonneg ((slope eq r).symm ▸ (show 0 ≤ 16*r^2*gap x y u v by positivity) :
      0 ≤ multiplier r x * multiplier r y - multiplier r u * multiplier r v) (mul_nonneg (a u) (a v))
    have step (z : ℝ) : raw q (n+1+1) z = multiplier r z * raw q (n+1) z :=
      product_step p lt _ _
    simp only [step]
    linear_combination multiplier r w ^ 2 * ih + multiplier q w ^ 2 * g + multiplier q w ^ 2 * b

theorem product_comparison {w : ℝ} (l : ∀ r : ℝ, 0 < r → multiplier r w ^ 2 ≤ multiplier r x * multiplier r y)
    (m : 0 < multiplier q w) (p : 0 < q) (lt : q < 1) (eq : coord x + coord y = coord u + coord v)
    (h : 0 ≤ gap x y u v) :
    16*q^2 * gap x y u v * theta q w ^ 2 ≤
    multiplier q w ^ 2 * (theta q x * theta q y - theta q u * theta q v) := by
  refine le_of_tendsto_of_tendsto
    (((converges p lt w).pow 2).const_mul _)
    ((((converges p lt x).mul (converges p lt y)).sub
      ((converges p lt u).mul (converges p lt v))).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [stage,div_pow,div_mul_div_comm,← sq,← sub_div]
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (finite_comparison l m p lt eq h k) (sq_nonneg _)
theorem bottom (q : ℝ) : multiplier q π = (1-q)^2 := by rw [multiplier,cos_pi];ring

theorem lower (x y r : ℝ) (p : 0 < r) :
    multiplier r π ^ 2 ≤ multiplier r x * multiplier r y := by
  rw [bottom,← pow_mul]
  exact pair_lower p.le x y

theorem finite (p : 0 < q) (lt : q < 1) (eq : coord x + coord y = coord u + coord v)
    (h : 0 ≤ gap x y u v) (n : ℕ) :
    16*q^2 * gap x y u v * raw q (n+1) π ^ 2 ≤
    (1-q)^4 * (raw q (n+1) x * raw q (n+1) y - raw q (n+1) u * raw q (n+1) v) := by
  simpa only [bottom,← pow_mul] using finite_comparison (w := π) (lower x y)
    (by rw [bottom];have := sub_pos.mpr lt;positivity) p lt eq h n

theorem product (p : 0 < q) (lt : q < 1) (eq : coord x + coord y = coord u + coord v)
    (h : 0 ≤ gap x y u v) :
    16*q^2 * gap x y u v * theta q π ^ 2 ≤
    (1-q)^4 * (theta q x * theta q y - theta q u * theta q v) := by
  simpa only [bottom,← pow_mul] using product_comparison (w := π) (lower x y)
    (by rw [bottom];have := sub_pos.mpr lt;positivity) p lt eq h


end Dipolar.AngularProduct
