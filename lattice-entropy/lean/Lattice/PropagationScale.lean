module

public import Lattice.RationalDegree

/-!
# Balancing the boundary thickness and the row error
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped Classical
open Lattice.RationalDegree (radius radius_le)
namespace Lattice.PropagationScale

variable {q σ R C L : ℝ} {n r k : ℕ}

theorem power_error (hn : 1 ≤ n) (hC : 0 ≤ C)
    (t : R ≤ (2*(n:ℝ))^((k:ℝ)*q)) :
    R*(C/(n:ℝ)^k)^q ≤ 2^((k:ℝ)*q)*C^q := by
  have np : (0:ℝ)<n := by positivity
  refine (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (C/(n:ℝ)^k)^q)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) np.le,Real.div_rpow hC (by positivity),
    Real.rpow_mul np.le,Real.rpow_natCast]
  field_simp

theorem choose (hσ : 0 < σ) (hq : 0 < q) :
    ∃ k : ℕ, ∀ r : ℕ, 1 ≤ r → ∃ n : ℕ, 1 ≤ n ∧ n * radius n ≤ 30*r ∧
      (n:ℝ)*radius n ≤ 30*(r:ℝ)^σ ∧
      (r:ℝ) ≤ (2*(n:ℝ))^((k:ℝ)*q) := by
  let β := min σ 1/3
  have b : 0 < β := by dsimp [β]; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(q*β))
  have hk' := (div_lt_iff₀ (by positivity : 0 < q*β)).mp hk
  refine ⟨k,fun r hr => ?_⟩
  have u : (1:ℝ) ≤ r := by exact_mod_cast hr
  have p : (0:ℝ) < r := by positivity
  let s := (r:ℝ)^β
  let n := ⌊s⌋₊
  have hs : 1 ≤ s := Real.one_le_rpow u b.le
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hs)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a : (n:ℝ) ≤ s := Nat.floor_le (by positivity)
  have v : s ≤ 2*n := by
    have t : s < (n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have small : (n:ℝ)*radius n ≤ 30*((r:ℝ)^min σ 1) := by
    calc
      _ ≤ (n:ℝ)*(30*(n:ℝ)^2) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast radius_le hn) (by positivity)
      _ = 30*(n:ℝ)^3 := by ring
      _ ≤ 30*s^3 := by gcongr
      _ = _ := by
        have e : s^3 = (r:ℝ)^min σ 1 := by
          unfold s
          rw [← Real.rpow_natCast _ 3,← Real.rpow_mul p.le]
          congr 1
          unfold β
          push_cast
          ring
        rw [e]
  refine ⟨n,hn,?_,?_,?_⟩
  · have le : (n:ℝ)*radius n ≤ 30*(r:ℝ) := by
      refine small.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact (Real.rpow_le_rpow_of_exponent_le u (min_le_right σ 1)).trans_eq (Real.rpow_one _)
    exact_mod_cast le
  · exact small.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le u (min_le_left ..)) (by norm_num))
  calc
    _ = (r:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (r:ℝ)^(β*((k:ℝ)*q)) := Real.rpow_le_rpow_of_exponent_le u (by nlinarith)
    _ = s^((k:ℝ)*q) := Real.rpow_mul p.le _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) v (by positivity)

theorem squash (h : 0 ≤ L) (hn : 1 ≤ n) (k : ℕ) :
    L/(n:ℝ)^(2*k) ≤ ((L+1)/(n:ℝ)^k)^2 := by
  rw [div_pow,← pow_mul,mul_comm k 2]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg L]) (by positivity)

#print axioms choose

end Lattice.PropagationScale
