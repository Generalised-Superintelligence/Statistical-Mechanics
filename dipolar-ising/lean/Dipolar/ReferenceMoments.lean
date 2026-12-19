module

public import Dipolar.ReferenceUnits

/-!
# Exact moments of the reference weights

For the first profile the coefficient stores s² A(s). This avoids
division by an individual grid numerator. The moment of order 2j
then uses only the nonnegative exponent 2j−2.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.Packed Dipolar.ReferenceCode Dipolar.ReferenceSeries
open Dipolar.ReferenceUnits Dipolar.OddMesh Dipolar.WindowProfile
open Dipolar.WideEnclosure (A)
open Dipolar.WideProfile (B F)
open Dipolar.Homogeneous (Chart At)

namespace Dipolar.ReferenceMoments

def coeff (s : ℝ) (j : ℕ) := A s * height s j + B s * height (n s) j
def average (j : ℕ) := sample 96 (fun s => coeff s j)

variable {k m i j : ℕ} {u v : ℝ}

theorem weights (a : 0 ≤ u) (b : 0 ≤ v) (i : ℕ) (l : List ℤ) :
    Gives k m u v (Reciprocal.poly (lit M) (lit (siteNum i)) l)
      ((M:ℝ)^l.length * Reciprocal.eval l (site 96 i)) := by
  let z : Chart := ⟨k,m,u,v,M,lit M,a,b,by norm_num [M],constant _⟩
  have e : At z 1 (lit (siteNum i)) (site 96 i) := by
    change Gives k m u v _ ((M:ℝ)^1 * _)
    rw [pow_one,← base i]
    exact constant _
  exact Reciprocal.polynomial e l

theorem upper (a : 0 ≤ u) (b : 0 ≤ v) (i : ℕ) :
    Gives k m u v (hi i) ((unit:ℝ) * B (site 96 i)) := by
  rw [hi]
  convert weights a b i WideProfile.b using 1
  rw [show WideProfile.b.length = 8 by rfl,B,unit]
  push_cast
  ring

theorem lower (a : 0 ≤ u) (b : 0 ≤ v) (t : i ∈ range 96) :
    Gives k m u v (lo i) ((unit:ℝ) * A (site 96 i) * (site 96 i)^2) := by
  have s := (valid t).1
  have e := (constant (2*unit)).sub
    ((constant (M*(siteNum i)^2)).mul (weights (k:=k) (m:=m) a b i WideProfile.f))
  rw [lo]
  convert e using 1
  rw [show WideProfile.f.length = 5 by rfl,A,F,unit]
  push_cast
  rw [base i]
  field_simp

theorem power (a : 0 ≤ u) (b : 0 ≤ v) (t : i ∈ range 96) (j : ℕ) :
    Gives k m u v
      (lo i * lit (M^2*(siteNum i)^(2*(j+1)-2)) + hi i * lit ((mateNum i)^(2*(j+1))))
      ((unit:ℝ) * (M:ℝ)^(2*(j+1)) *
        (A (site 96 i)*(site 96 i)^(2*(j+1)) + B (site 96 i)*(n (site 96 i))^(2*(j+1)))) := by
  have e := ((lower (k:=k) (m:=m) a b t).mul (constant (M^2*(siteNum i)^(2*(j+1)-2)))).add
    ((upper a b i).mul (constant ((mateNum i)^(2*(j+1)))))
  convert e using 1
  rw [show 2*(j+1)-2 = 2*j by omega]
  push_cast
  rw [base i,reflected t]
  simp only [Nat.mul_add,Nat.mul_one,pow_add,mul_pow]
  ring

theorem evaluated (a : 0 ≤ u) (b : 0 ≤ v) (t : j < 34) :
    Gives k m u v (rcoef (j+1)) ((unit:ℝ) * (common:ℝ) * average j) := by
  rw [rcoef,moment]
  have g := (constant (Nat.factorial 96 / Nat.factorial (2*(j+1)) * M^(96-2*(j+1)))).mul
    (accumulate (k:=k) (m:=m) (fun _ l => power a b l j))
  convert g using 1
  unfold average sample
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← mul_assoc,mul_right_comm _ (unit:ℝ),clear (by omega : 2*(j+1) ≤ 96)]
  unfold coeff height common
  rw [Nat.cast_mul,Nat.cast_pow]
  ring

end Dipolar.ReferenceMoments
