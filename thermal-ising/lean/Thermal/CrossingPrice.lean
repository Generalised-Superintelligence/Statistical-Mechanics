module

public import Thermal.PressureAllocation
public import Thermal.PressureRemoval

/-!
# Charging the boundary code to occupied sites

Each crossing object contains a site from a prescribed boundary set.
An overcount by all such sites is harmless since the charges are
nonnegative. The inequality counts the first moment of the random
object costs, without any independence assumption.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullCut Thermal.SharedCode
namespace Thermal.CrossingPrice

variable {I Γ : Type*} [DecidableEq I]
variable (G : Model I Γ) (D T : Finset I)

def crosses (g : Γ) := ¬G.body g ⊆ D ∧ (G.body g ∩ D).Nonempty

def hits := ∀ g, crosses G D g → ∃ i ∈ T, i ∈ G.body g

instance decidable (g : Γ) : Decidable (crosses G D g) := by unfold crosses; infer_instance

variable [Fintype Γ] [DecidableEq Γ] {G D T} {Q : Finset I}

omit [DecidableEq Γ] in
theorem charge (h : hits G D T) (f : Γ → ℝ) (n : ∀ g, 0 ≤ f g)
    {r : ℝ} (c : ∀ i ∈ T, ∑ g ∈ univ.filter (fun g => i ∈ G.body g), f g ≤ r) :
    ∑ g, (if crosses G D g then f g else 0) ≤ T.card * r := by
  have u := sum_le_sum (s := T) c
  rw [sum_const,nsmul_eq_mul] at u
  apply le_trans _ u
  simp only [sum_filter]
  rw [sum_comm (s := T)]
  apply sum_le_sum
  intro g _
  have v (i : I) (_ : i ∈ T) : 0 ≤ if i ∈ G.body g then f g else 0 := by
    split
    · exact n g
    · exact le_rfl
  split
  next e =>
    obtain ⟨i,t,b⟩ := h g e
    simpa [b] using single_le_sum v t
  next => exact sum_nonneg v

theorem expected (G : Model I Γ) (Q D : Finset I) (w : Γ → ℝ) :
    HullGas.expect G Q 0 (fun A => total w (shared G D A)) =
      ∑ g, if crosses G D g then w g * chance G Q 0 g else 0 := by
  classical
  have e (A : Finset Γ) : shared G D A = univ.filter (fun g => g ∈ A ∧ crosses G D g) := by
    ext g; rw [shared,outer,mem_filter,mem_filter,mem_filter, and_iff_right (mem_univ _),crosses,and_assoc]
  simp only [HullGas.expect,e,total,chance,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases m : crosses G D g
  · simp only [m,and_true,ite_true,mul_ite,mul_zero]
    exact sum_congr rfl fun A _ => by rw [mul_comm]
  · simp [m]

theorem cost (h : hits G D T) {w b : Γ → ℝ} (p : ∀ g, 0 ≤ w g)
    {r : ℝ} (c : ∀ i ∈ T, ∑ g ∈ univ.filter (fun g => i ∈ G.body g),
      (exp (-b g) + w g * chance G Q 0 g) ≤ r) :
    allowance G D b + HullGas.expect G Q 0 (fun A => total w (shared G D A)) ≤ T.card * r := by
  rw [expected,allowance,← sum_add_distrib]
  apply le_trans _ (charge h _
    (fun g => add_nonneg (exp_pos _).le (mul_nonneg (p g) (HullGas.nonneg ..))) c)
  apply sum_le_sum
  intro g _
  simp only [fee,crosses]
  split <;> simp

end Thermal.CrossingPrice
