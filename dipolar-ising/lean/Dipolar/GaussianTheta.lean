module

public import Dipolar.GaussianProduct
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A minimum of the heat kernel on the circle

A normalized finite cosine sum converges to the Gaussian series.
At every finite stage multiplication by the next factor preserves
nonnegativity and the minimum at π.
-/

@[expose] public section
noncomputable section
open Filter Topology Real
open Dipolar.GaussianProduct
namespace Dipolar.GaussianTheta

def theta (q x : ℝ) := ∑' k : ℤ, gaussian q k * cos (k*x)
def raw (q : ℝ) (n : ℕ) (x : ℝ) := ∑' k : ℤ, coeff q n k * cos (k*x)
def stage (q : ℝ) (n : ℕ) (x : ℝ) := raw q n x / coeff q n 0
def multiplier (t x : ℝ) := 1 + t^2 + 2*t*cos x

variable {q : ℝ}

theorem cosine_sum {c : ℤ → ℝ} (s : Summable c) (f : ℤ → ℝ) :
    Summable (fun k => c k * cos (f k)) := by
  refine s.abs.of_norm_bounded fun k => ?_
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem shift_sum {c : ℤ → ℝ} (s : Summable c) (x : ℝ) :
    (∑' k : ℤ, (c (k-1) + c (k+1)) * cos (k*x)) =
      2 * cos x * ∑' k : ℤ, c k * cos (k*x) := by
  have a : Summable (fun k : ℤ => c (k-1)) :=
    s.comp_injective (i := fun k : ℤ => k-1) (fun _ _ eq => sub_left_injective eq)
  have b : Summable (fun k : ℤ => c (k+1)) :=
    s.comp_injective (i := fun k : ℤ => k+1) (fun _ _ eq => add_right_cancel eq)
  simp_rw [add_mul]
  rw [(cosine_sum a _).tsum_add (cosine_sum b _),
    ← (Equiv.addRight (1:ℤ)).tsum_eq (fun k => c (k-1) * cos (k*x)),
    ← (Equiv.addRight (-1:ℤ)).tsum_eq (fun k => c (k+1) * cos (k*x))]
  change (∑' k : ℤ, c (k + 1 - 1) * cos ((↑(k+1:ℤ):ℝ)*x)) +
    (∑' k : ℤ, c (k + -1 + 1) * cos ((↑(k+ -1:ℤ):ℝ)*x)) = _
  simp only [add_sub_cancel_right,show ∀ j : ℤ, j + -1 + 1 = j by omega,Int.cast_add,Int.cast_neg,Int.cast_one]
  rw [← (cosine_sum s (fun k => ((k:ℝ)+1)*x)).tsum_add (cosine_sum s (fun k => ((k:ℝ)+ -1)*x)),← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [add_mul,one_mul,add_mul,neg_one_mul,← sub_eq_add_neg,cos_add,cos_sub]
  ring

theorem raw_zero (q x : ℝ) : raw q 0 x = 1 := by
  simp [raw,coeff,ite_mul]

theorem product_step (p : 0 < q) (lt : q < 1) (n : ℕ) (x : ℝ) :
    raw q (n+1) x = multiplier (factor q n) x * raw q n x := by
  have s := coeff_sum p lt n
  have a : Summable (fun k : ℤ => coeff q n (k-1)) :=
    s.comp_injective (i := fun k : ℤ => k-1) (fun _ _ eq => sub_left_injective eq)
  have b : Summable (fun k : ℤ => coeff q n (k+1)) :=
    s.comp_injective (i := fun k : ℤ => k+1) (fun _ _ eq => add_right_cancel eq)
  have ab : Summable (fun k : ℤ => coeff q n (k-1) + coeff q n (k+1)) := a.add b
  have r := (cosine_sum s (fun k => k*x)).mul_left (1 + factor q n ^ 2)
  have u := (cosine_sum ab (fun k => k*x)).mul_left (factor q n)
  unfold raw multiplier
  simp only [coeff,add_mul (1 + _ ^ 2) (2 * _ * cos x),add_mul (_ * coeff q n _) (_ * _),
    mul_assoc _ (coeff q n _) (cos _),mul_assoc _ (coeff q n _ + _) (cos _)]
  rw [r.tsum_add u,tsum_mul_left,tsum_mul_left,shift_sum s]
  ring

theorem finite_minimum (p : 0 < q) (lt : q < 1) (n : ℕ) (x : ℝ) :
    0 ≤ raw q n π ∧ raw q n π ≤ raw q n x := by
  induction n with
  | zero => simp [raw_zero]
  | succ n ih =>
    have h : 0 ≤ multiplier (factor q n) π := by
      rw [multiplier,cos_pi]; nlinarith [sq_nonneg (1-factor q n)]
    have ge : multiplier (factor q n) π ≤ multiplier (factor q n) x := by
      rw [multiplier,multiplier,cos_pi]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (neg_one_le_cos x)
        (mul_nonneg (by norm_num) (factor_pos p _).le))
    rw [product_step p lt,product_step p lt]
    exact ⟨mul_nonneg h ih.1,mul_le_mul ge ih.2 ih.1 (h.trans ge)⟩

theorem converges (p : 0 < q) (lt : q < 1) (x : ℝ) :
    Tendsto (fun n => stage q n x) atTop (𝓝 (theta q x)) := by
  have e (n : ℕ) : stage q n x = ∑' k : ℤ, normalized q n k * cos (k*x) := by
    rw [stage,raw,← tsum_div_const]
    refine tsum_congr fun k => ?_
    rw [normalized,div_mul_eq_mul_div]
  simp_rw [e]
  exact tendsto_tsum_of_dominated_convergence (gaussian_sum p lt)
    (fun k => (coefficient_limit p lt k).mul_const _) (Eventually.of_forall fun n k => by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (majorant p lt n k))

theorem minimum (p : 0 < q) (lt : q < 1) (x : ℝ) : 0 ≤ theta q π ∧ theta q π ≤ theta q x :=
  ⟨ge_of_tendsto (converges p lt π) (Eventually.of_forall fun n =>
    div_nonneg (finite_minimum p lt n π).1 (central p n).le),
    le_of_tendsto_of_tendsto (converges p lt π) (converges p lt x)
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right
        (finite_minimum p lt n x).2 (central p n).le)⟩

end Dipolar.GaussianTheta
