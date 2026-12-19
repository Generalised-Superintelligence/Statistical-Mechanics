module

public import Thermal.WholeHull

/-!
# Excluding selected objects

Use the original Gibbs law and condition on the event that every
occupied object belongs to the smaller catalogue. The empty plan
has positive probability under every such restriction.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.WholeHull

namespace Thermal.Catalogue

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ]
variable (G : Model I Γ) (D : Finset I) (h : Γ → ℝ) (H : Finset Γ)

def keep (H A : Finset Γ) : ℝ := if A ⊆ H then 1 else 0

def remain := HullGas.expect G D h (keep H)

def numerator (f : Finset Γ → ℝ) := HullGas.expect G D h (fun A => keep H A * f A)

def probOf (g : Γ) := numerator G D h H (fun A => if g ∈ A then 1 else 0) / remain G D h H

omit [Fintype Γ] in
theorem nn (H A : Finset Γ) : 0 ≤ keep H A := by unfold keep; split <;> simp

theorem positive : 0 < remain G D h H := by
  unfold remain HullGas.expect
  apply sum_pos' (fun A _ => mul_nonneg (live ..).le (nn ..))
  exact ⟨∅,HullGas.empty ..,by simpa [keep] using live G D h ∅⟩

theorem all : remain G D h univ = 1 := by
  simp [remain,HullGas.expect,keep,unit]

theorem norm (g : Γ) : 0 ≤ probOf G D h H g := by
  unfold probOf numerator HullGas.expect
  refine div_nonneg (sum_nonneg fun A _ => mul_nonneg (live ..).le
    (mul_nonneg (nn ..) ?_)) (positive ..).le
  dsimp only
  split <;> simp

theorem excluded {g : Γ} (b : g ∉ H) : probOf G D h H g = 0 := by
  unfold probOf numerator HullGas.expect
  suffices ∀ A : Finset Γ, keep H A * (if g ∈ A then (1:ℝ) else 0) = 0 by simp [this]
  intro A
  by_cases y : A ⊆ H
  · simp [show g ∉ A from fun a => b (y a)]
  simp [keep,y]

theorem total_prob (S : Finset Γ) :
    (∑ g ∈ S, probOf G D h H g) =
      numerator G D h H (total (test S)) / remain G D h H := by
  unfold probOf numerator HullGas.expect
  rw [← sum_div,sum_comm]
  congr 1
  refine sum_congr rfl fun A _ => ?_
  simp only [← mul_sum]
  have e : ∑ g ∈ S, (if g ∈ A then (1:ℝ) else 0) = total (test S) A := by
    simp only [total,test,← sum_filter,filter_mem_eq_inter,inter_comm]
  rw [e]

theorem missing (S : Finset Γ) :
    remain G D h H - remain G D h (H \ S) ≤
      (∑ g ∈ S, probOf G D h H g) * remain G D h H := by
  rw [total_prob,div_mul_cancel₀ _ (positive ..).ne']
  unfold remain numerator HullGas.expect
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro A _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (live ..).le
  by_cases e : A ⊆ H
  · by_cases b : A ⊆ H \ S
    · have p : 0 ≤ total (test S) A := sum_nonneg fun _ _ => by unfold test; split <;> norm_num
      simpa [keep,e,b] using p
    have i : ∃ g ∈ A, g ∈ S := by
      by_contra! m
      exact b (fun g a => mem_sdiff.mpr ⟨e a,m g a⟩)
    obtain ⟨g,a,v⟩ := i
    have p := single_le_sum (f := test S) (fun _ _ => by unfold test; split <;> norm_num) a
    simpa [keep,e,b,test,v,total] using p
  · simp [keep,e,show ¬ A ⊆ H \ S from fun a => e (a.trans sdiff_subset)]

theorem partition : remain G D h H =
    (∑ A ∈ (plans G D).filter (fun A => A ⊆ H), exp (score G h A)) / Z G D h := by
  simp only [remain,HullGas.expect,keep,prob,mul_ite,mul_one,mul_zero,← sum_filter,sum_div]

end Thermal.Catalogue
