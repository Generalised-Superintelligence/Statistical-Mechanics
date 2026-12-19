module

public import Thermal.Influence

/-!
# The pressure price of excluding sites

Forbidding every hull through one site changes the partition sum
by exactly the probability of vacancy. This controls arbitrary
deletions with the same frequency input as the susceptibility bound.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.Occupancy
namespace Thermal.PressureRemoval

variable {I Γ : Type*} [Fintype Γ] [DecidableEq I] [DecidableEq Γ]
variable {G : Model I Γ} {D : Finset I} {h : Γ → ℝ}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}

theorem log_price {x y : ℝ} (a : 0 < x) (b : 0 < y)
    (e : 1 - y/x ≤ η) (v : 2*η ≤ 1) (s : 0 ≤ η) : log x - log y ≤ 2*η := by
  have p : (1-η)*x ≤ y := by
    exact (le_div_iff₀ a).mp (by linarith)
  have d : x ≤ (1+2*η)*y := by
    have t := mul_le_mul_of_nonneg_left p (show 0 ≤ 1+2*η by positivity)
    have z := mul_nonneg (mul_nonneg s (show 0 ≤ 1-2*η by linarith)) a.le
    linarith only [t,z]
  rw [← log_div a.ne' b.ne']
  exact (log_le_sub_one_of_pos (div_pos a b)).trans
    (by linarith only [(div_le_iff₀ b).mpr d])

theorem occupied (u : Dilute G valid η B) (w : valid D h) (i : I) (m : i ∈ D) :
    1 - Z G (D.erase i) h / Z G D h ≤ η := by
  have c : 1 - Z G (D.erase i) h / Z G D h = ∑ g ∈ choices G D i, chance G D h g :=
    by linarith only [ratio G D h i]
  rw [c]
  exact (sum_le_sum fun g _ => le_mul_of_one_le_right (nonneg ..) (one G g)).trans
    (u.frequency w i m)

theorem site (u : Dilute G valid η B) (w : valid D h) (i : I) :
    log (Z G D h) - log (Z G (D.erase i) h) ≤ 2*η := by
  by_cases m : i ∈ D
  · exact log_price (positive ..) (positive ..) (occupied u w i m) (small u) u.rare
  · rw [erase_eq_of_notMem m,sub_self]
    exact mul_nonneg (by norm_num) u.rare

theorem erase (u : Dilute G valid η B) (w : valid D h) (A : Finset I) :
    log (Z G D h) - log (Z G (D \ A) h) ≤ A.card * (2*η) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have e : D \ insert i A = (D \ A).erase i := by ext; simp; tauto
    rw [e,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [ih,site u (u.restrict w (show D \ A ⊆ D from sdiff_subset)) i]

theorem compare (u : Dilute G valid η B) (w : valid D h) {A : Finset I} (a : A ⊆ D) :
    log (Z G D h) - log (Z G A h) ≤ (D \ A).card * (2*η) := by
  have e : D \ (D \ A) = A := by
    ext i; simp; exact fun h => a h
  simpa only [e] using erase u w (D \ A)

end Thermal.PressureRemoval
