module

public import Thermal.CutEntropy

/-!
# Averaging the charge across a cut

The conditional expectation over the free region is used before
taking absolute values. Taking absolute values of individual bonds
here would require a first spatial moment of the interaction.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullCut
open Thermal.HullScore Thermal.CutWeights Thermal.CutEntropy
namespace Thermal.CutAverage

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable (G : Model I Γ) (Q D : Finset I)

def gain (O : Finset Γ) :=
  avg G (HullCut.free G D O) (influence G O) (influence G O)

def charge (i : I) := HullGas.expect G Q 0 (fun A => site G A i)

variable {G Q D}

omit [DecidableEq Γ] [DecidableEq I] in
theorem constant (G : Model I Γ) (Q : Finset I) (c : ℝ) :
    HullGas.expect G Q 0 (fun _ => c) = c := by
  simp only [HullGas.expect,← sum_mul,unit,one_mul]

omit [DecidableEq Γ] [DecidableEq I] in
theorem linear (G : Model I Γ) (Q : Finset I) (f g : Finset Γ → ℝ) (a b : ℝ) :
    HullGas.expect G Q 0 (fun A => a*f A + b*g A) =
      a*HullGas.expect G Q 0 f + b*HullGas.expect G Q 0 g := by
  simp only [HullGas.expect,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm ..

omit [DecidableEq Γ] [DecidableEq I] in
theorem mono {f g : Finset Γ → ℝ} (u : ∀ A, G.legal Q A → f A ≤ g A) :
    HullGas.expect G Q 0 f ≤ HullGas.expect G Q 0 g :=
  sum_le_sum fun A a => mul_le_mul_of_nonneg_left (u A ((mem G).mp a)) (live ..).le

omit [DecidableEq Γ] in
theorem allocated (G : Model I Γ) (Q D : Finset I) :
    ∑ i ∈ D, charge G Q i =
      HullGas.expect G Q 0 (fun A => ∑ i ∈ D, site G A i) := by
  simp only [charge,HullGas.expect,mul_sum]
  rw [sum_comm]

theorem one_exterior (s : D ⊆ Q) (O : Finset Γ) :
    ∑ A ∈ fiber G Q D O, prob G Q 0 A * cross G D A =
      ∑ A ∈ fiber G Q D O, prob G Q 0 A * gain G D (outer G D A) := by
  by_cases v : (fiber G Q D O).Nonempty
  · calc
      _ = ∑ A ∈ fiber G Q D O, prob G Q 0 A * total (influence G O) (inner G D A) :=
        sum_congr rfl fun A a => by rw [cross,(mem_filter.mp a).2]
      _ = weight G Q D O * gain G D O := conditional s v (total (influence G O))
      _ = ∑ A ∈ fiber G Q D O, prob G Q 0 A * gain G D O := by
        rw [← probability s v,sum_mul]
      _ = _ := sum_congr rfl fun _ a => by rw [(mem_filter.mp a).2]
  · rw [not_nonempty_iff_eq_empty.mp v,sum_empty,sum_empty]

theorem identity (G : Model I Γ) (s : D ⊆ Q) :
    HullGas.expect G Q 0 (cross G D) =
      HullGas.expect G Q 0 (fun A => gain G D (outer G D A)) := by
  rw [HullGas.expect,HullGas.expect,← sum_fiberwise (plans G Q) (outer G D),
    ← sum_fiberwise (plans G Q) (outer G D) (fun A => prob G Q 0 A * gain G D (outer G D A))]
  exact sum_congr rfl fun O _ => one_exterior s O

omit [DecidableEq Γ] [DecidableEq I] in
theorem add (G : Model I Γ) (Q : Finset I) (f g : Finset Γ → ℝ) :
    HullGas.expect G Q 0 (fun A => f A + g A) =
      HullGas.expect G Q 0 f + HullGas.expect G Q 0 g := by
  simp only [HullGas.expect,mul_add,sum_add_distrib]

omit [DecidableEq Γ] [DecidableEq I] in
theorem sub (G : Model I Γ) (Q : Finset I) (f g : Finset Γ → ℝ) :
    HullGas.expect G Q 0 (fun A => f A - g A) =
      HullGas.expect G Q 0 f - HullGas.expect G Q 0 g := by
  simp only [HullGas.expect,mul_sub,sum_sub_distrib]

omit [DecidableEq Γ] [DecidableEq I] in
theorem half (G : Model I Γ) (Q : Finset I) (f : Finset Γ → ℝ) :
    HullGas.expect G Q 0 (fun A => f A / 2) =
      HullGas.expect G Q 0 f / 2 := by
  simp only [HullGas.expect,← mul_div_assoc,← sum_div]

end Thermal.CutAverage
