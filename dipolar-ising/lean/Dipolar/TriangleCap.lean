module

public import Dipolar.MixedOrder

/-!
# Uniform caps on the cost of the three projected jumps

Three cosine drops from a closed triangle have squared norm at most
eight. Cauchy's inequality therefore bounds their mixed cost by
eight, attained at two opposite phases and one zero phase.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.HermiteWeights Dipolar.StripeContact Dipolar.EdgeSeries
open Dipolar.TriangleLift Dipolar.TriangleSymbol

namespace Dipolar.TriangleCap

theorem three (u v : ℝ) :
    (1-cos u)^2 + (1-cos v)^2 + (1-cos (u+v))^2 ≤ 8 := by
  have a := congrArg (fun t : ℝ => t^2)
    (show cos (u+v) - cos u*cos v = -(sin u*sin v) by rw [cos_add];ring)
  rw [neg_sq,mul_pow,sin_sq,sin_sq] at a
  have b (t : ℝ) : 0 ≤ 1+cos t := by linarith only [neg_one_le_cos t]
  have c : 0 ≤ 1-cos u*cos v := sub_nonneg.mpr
    (le_trans (le_abs_self _) (by rw [abs_mul];exact
      (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one v)).trans (abs_cos_le_one u)))
  linarith only [a,mul_nonneg (b u) (b v),mul_nonneg (b (u+v)) c]

theorem squared (a b : ℕ) (x : ℝ) :
    drop a x ^ 2 + drop b x ^ 2 + drop (a+b) x ^ 2 ≤ 8 := by
  simpa only [drop,cosine,Nat.cast_add,add_mul] using three (a*x) (b*x)

theorem price_eight (a b : ℕ) (x y : ℝ) : TriangleSymbol.price a b x y ≤ 8 := by
  unfold TriangleSymbol.price
  linarith only [squared a b x,squared a b y,
    sq_nonneg (drop a x - drop (a+b) y),sq_nonneg (drop (a+b) x - drop a y),
    sq_nonneg (drop b x - drop b y)]

theorem cap (h : ℕ) (b : ℕ → ℕ) (x y : ℝ) : P h b x y ≤ 8 * mass h := by
  rw [mass,mul_comm,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have t := (mem_Ico.mp hi).1
  exact mul_le_mul_of_nonneg_left (price_eight _ _ _ _)
    (HermiteWeights.positive h (by omega))

def axis (h : ℕ) (b : ℕ → ℕ) (y : ℝ) :=
  2 * ∑ i ∈ long h, H h i * (drop (small b i) y + drop (b i) y + drop i y)

theorem directional (h : ℕ) {b : ℕ → ℕ} (l : Legal h b) (x y : ℝ) :
    P h b x y ≤ axis h b y := by
  have t (x : ℝ) (i : ℕ) : 0 ≤ drop i x ∧ drop i x ≤ 2 :=
    ⟨sub_nonneg.mpr (cos_le_one _),by unfold drop cosine;linarith only [neg_one_le_cos ((i:ℝ)*x)]⟩
  rw [axis,mul_sum]
  apply sum_le_sum
  intro i hi
  have s := (mem_Ico.mp hi).1
  rw [mul_left_comm (2:ℝ),TriangleSymbol.price,lengths l hi]
  apply mul_le_mul_of_nonneg_left _ (HermiteWeights.positive _ (by omega))
  linarith only [mul_le_mul_of_nonneg_right (t x (small b i)).2 (t y i).1,
    mul_le_mul_of_nonneg_right (t x i).2 (t y (small b i)).1,
    mul_le_mul_of_nonneg_right (t x (b i)).2 (t y (b i)).1]

end Dipolar.TriangleCap
