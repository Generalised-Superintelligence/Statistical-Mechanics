module

public import Thermal.FillingCode
public import Thermal.VacancyScan

/-!
# Two bounds for the omitted hulls

For large contours charge half of the contour energy to their support.
The other half pays the entropy of all shapes, after summing over the
interior of a fixed contour. For bounded contours a fixed description
length suffices, even with every filling counted separately.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.Occupancy
open Thermal.ShapeSum Thermal.FillingCode
namespace Thermal.ShapeTail

variable {I Γ Λ : Type*} [Fintype Γ] [DecidableEq I] [DecidableEq Λ]
variable {G : Model I Γ} {s : Γ → Λ} {n : Λ → ℕ} {K τ : ℝ} {p : Γ → ℝ}
variable {m : ℕ}

def short (s : Γ → Λ) (n : Λ → ℕ) (m : ℕ) (g : Γ) := n (s g) < m

instance (s : Γ → Λ) (n : Λ → ℕ) (m : ℕ) (g : Γ) : Decidable (short s n m g) :=
  inferInstanceAs (Decidable (n (s g) < m))

def rest (s : Γ → Λ) (n : Λ → ℕ) (m : ℕ) (p : Γ → ℝ) (g : Γ) :=
  if short s n m g then 0 else p g

theorem expensive (t : 0 ≤ τ) (a : ∀ g, 0 ≤ p g) (b : rare s n τ p) (m : ℕ) :
    rare s n (τ/2) (fun g => exp (m*(τ/2)) * rest s n m p g) := by
  intro l
  by_cases h : n l < m
  · exact (sum_eq_zero (fun g k => by
      simp [rest,short,(mem_filter.mp k).2,h])).trans_le (by positivity)
  rw [← mul_sum]
  have e (g : Γ) : rest s n m p g ≤ p g := by unfold rest; split; exact a _; exact le_rfl
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum fun g _ => e g).trans (b l)) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_nat_mul,exp_le_exp]
  have r : (m:ℝ) ≤ (n l+1:ℕ) := by exact_mod_cast (show m ≤ n l+1 by omega)
  linarith only [mul_le_mul_of_nonneg_right r t]

theorem tail (l : Layout G s n K) (t : 0 ≤ τ) (e : ratio K (τ/2) < 1)
    (a : ∀ g, 0 ≤ p g) (b : rare s n τ p) (m : ℕ) (i : I) :
    ∑ g ∈ hit G i, rest s n m p g ≤ exp (-(m*(τ/2))) * budget K (τ/2) := by
  have v (g : Γ) : 0 ≤ rest s n m p g := by unfold rest; split; exact le_rfl; exact a g
  have z := FillingCode.weighted l e (fun g => mul_nonneg (exp_pos _).le (v g))
    (expensive t a b m) i (a := fun _ => 1) zero_le_one
    (fun g => by rw [one_mul]; exact one_le_pow₀ (by norm_num))
  simp only [one_mul,← mul_sum] at z
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  exact z

omit [Fintype Γ] [DecidableEq Λ] [DecidableEq I] in
theorem length_le {j : ℕ} (u : 0 ≤ τ) (v : j < m) :
    length τ j ≤ (τ+1) * 64^m :=
  (length_bound u j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) v) (by positivity))

theorem small_count (l : Layout G s n K) (t : 0 ≤ τ) (e : ratio K τ < 1)
    {w : ℝ} (a : 0 ≤ w) (b : ∀ g, p g ≤ if short s n m g then w else 0) (i : I) :
    ∑ g ∈ hit G i, p g ≤ w * (exp ((τ+1)*64^m) * budget K τ) := by
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (word l e i) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun g _ => (b g).trans ?_
  split
  next h =>
    rw [mul_assoc,← exp_add]
    exact le_mul_of_one_le_right a (one_le_exp_iff.mpr (by
      linarith only [length_le t (show n (s g) < m from h)]))
  next => positivity

end Thermal.ShapeTail
