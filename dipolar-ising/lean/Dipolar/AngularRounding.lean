module

public import Dipolar.AngularRatio

/-!
# Downward rounding of the Jacobi coefficients
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SecondPolynomial (X)
open Dipolar.AngularTable
namespace Dipolar.AngularRounding

theorem size : (0:ℝ) < S := by exact_mod_cast (show 0 < S by decide)
theorem mesh : (0:ℝ) < N := by exact_mod_cast (show 0 < N by decide)
theorem radix : (0:ℝ) < B := by exact_mod_cast (show 0 < B by decide)
theorem target : (0:ℝ) < T := by exact_mod_cast (show 0 < T by decide)

theorem floor (a b : ℕ) : ((a/b : ℕ):ℝ) * b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

theorem power (q : ℝ) (k : ℕ) : factor q k = q^(2*k+1) := by
  rw [factor,pow_succ q (2*k),← pow_mul,mul_comm]

theorem round_factor (i k : ℕ) :
    (entry i k : ℝ)/S ≤ AngularRatio.ratio (factor ((i:ℝ)/N) k) := by
  let a := i^(2*k+1)
  let b := N^(2*k+1)
  have hb : 0 < (b:ℝ) := by dsimp [b];push_cast;have := mesh;positivity
  have e := floor (2*S*a*b) (a^2+b^2)
  change (entry i k : ℝ) * ((↑(a^2+b^2:ℕ)):ℝ) ≤ ↑(2*S*a*b:ℕ) at e
  push_cast at e
  rw [power,div_pow,show (i:ℝ)^(2*k+1) = a by simp [a],
    show (N:ℝ)^(2*k+1) = b by simp [b],AngularRatio.ratio]
  have h := size
  field_simp
  linarith only [e]

theorem round (i k : ℕ) {q : ℝ} (l : (i:ℝ)/N ≤ q) (p : 0 < q) (h : q < 1) :
    (entry i k : ℝ)/S ≤ AngularRatio.ratio (factor q k) := by
  have a : 0 ≤ (i:ℝ)/N := by positivity
  exact (round_factor i k).trans (AngularRatio.monotone (by rw [power]; positivity)
    (by rw [power,power];exact pow_le_pow_left₀ a l _) (factor_lt p h _).le)

theorem factor_cap (i k : ℕ) : entry i k ≤ S := by
  have h := (round_factor i k).trans
    (AngularRatio.bounds (show 0 ≤ factor ((i:ℝ)/N) k by rw [power];positivity)).2
  exact_mod_cast (div_le_one size).mp h

def digit (i k : ℕ) : ℝ := (entry i k : ℝ)/S

theorem coefficients (i k : ℕ) (t : ℝ) :
    (F (entry i k) : ℝ) + M (entry i k)*t = (B:ℝ)*AngularRatio.edge (digit i k) t ∧
    (D (entry i k) : ℝ) = (B:ℝ)*(digit i k)^2 := by
  have h := factor_cap i k
  have e : entry i k * entry i k ≤ B + 3*S*entry i k :=
    Nat.le_add_left_of_le (Nat.mul_le_mul_right _ (by omega))
  unfold F M D AngularRatio.edge AngularRatio.base AngularRatio.slope digit
  rw [Nat.cast_sub e]
  unfold B
  push_cast
  have r := size
  constructor <;> field_simp
  ring

end Dipolar.AngularRounding
