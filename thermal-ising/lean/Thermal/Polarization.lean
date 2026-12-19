module

public import Thermal.Specification

/-!
# Changing the boundary inside a finite set

For symmetric, absolutely summable couplings, the change in energy is
the polarization of the configuration difference with the configuration
sum. Only the first site has to be in the finite set. There is no
truncation of the second site or of its interaction with the exterior.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Cuts Thermal.Specification

namespace Thermal.Polarization

variable {I : Type} {A : Finset I} {x y : Config I} (P : Pair I)

def term (x y : Config I) (i j : I) :=
  P.K i j * (sign y i - sign x i) * (sign y j + sign x j)

theorem pair (x y : Config I) (i j : I) :
    term P x y i j + term P x y j i =
    2 * (bond P y i j - bond P x i j) := by
  unfold term bond
  rw [P.sym j i]
  ring

theorem converges (x y : Config I) (i : I) : Summable (term P x y i) := by
  apply ((P.finite i).mul_right 4).of_norm_bounded
  intro j
  simp only [term,Real.norm_eq_abs,abs_mul,sign]
  split_ifs <;> norm_num <;> linarith [abs_nonneg (P.K i j)]

theorem internal (x y : Config I) (A : Finset I) :
    ∑ i ∈ A, ∑ j ∈ A, term P x y j i =
    (∑ i ∈ A, ∑ j ∈ A, bond P y i j) - ∑ i ∈ A, ∑ j ∈ A, bond P x i j := by
  have eq : (∑ i ∈ A, ∑ j ∈ A, term P x y i j) +
      (∑ i ∈ A, ∑ j ∈ A, term P x y j i) =
      2 * ((∑ i ∈ A, ∑ j ∈ A, bond P y i j) - ∑ i ∈ A, ∑ j ∈ A, bond P x i j) := by
    simp only [← sum_add_distrib,← sum_sub_distrib,pair,mul_sum]
  rw [sum_comm (s := A) (t := A) (f := term P x y)] at eq
  linarith

theorem change [Countable I] (same : ∀ j ∉ A, y j = x j) :
    energy P A y - energy P A x = (∑ i ∈ A, ∑' j, term P x y i j) / 2 := by
  have ext (i : I) (j : I) (v : j ∉ A) : term P x y j i = 0 := by
    simp [term,sign,same j v]
  have hl (i : I) : 2 * (row P i y - row P i x) =
      (∑' j, term P x y i j) + ∑ j ∈ A, term P x y j i := by
    have s : Summable fun j => term P x y j i :=
      summable_of_ne_finset_zero (s := A) (ext i)
    rw [row,row,← (summable_bond P y i).tsum_sub (summable_bond P x i),
      ← tsum_mul_left,← show (∑' j, term P x y j i) = ∑ j ∈ A, term P x y j i from tsum_eq_sum (ext i),← (converges P x y i).tsum_add s]
    exact tsum_congr fun j => (pair P x y i j).symm
  have z := sum_congr (s₁ := A) (s₂ := A) rfl (fun i _ => hl i)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,internal] at z
  unfold energy
  linarith

end Thermal.Polarization
