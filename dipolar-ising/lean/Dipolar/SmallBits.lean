module

public import Dipolar.SmallScan
public import Dipolar.SecondCounting

/-!
# Exact counts of the axial, rectangular and triangular patterns
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
open Dipolar.SecondScan (bar lo hi all8 byte field sign)
open Finset Dipolar.SmallScan
open Dipolar.SecondBits (sumBits truncate byte_value)
open Dipolar.SecondCounting (isolated same gap)
namespace Dipolar.SmallBits

def short (n : Span) := n.a ≤ 5 ∧ n.b ≤ 5 ∧ n.c ≤ 5
def pixel (n : Span) (z : ℕ) (p : Bool) (j : ℕ) := p ^^ flag n (j-5:ℤ) z

theorem size {n : Span} (q : short n) : height n+5 ≤ 24 := by
  unfold short at q
  unfold height
  omega

theorem pop_value (x m : ℕ) (b : m ≤ 24) : pop m x = sumBits m x := by
  have t : pop m x = sumBits 24 (x%2^m) := by
    simp only [pop,byte_value,sumBits,Nat.testBit_shiftRight]
    rw [show 24 = 16+8 by rfl,sum_range_add]
    congr 1
    rw [show 16 = 8+8 by rfl,sum_range_add]
  rw [t,← truncate x m m le_rfl]
  exact (sum_subset (range_mono b) (fun i _ h => by
    simp [Nat.testBit_mod_two_pow,show ¬ i < m by simpa using h])).symm

theorem field_bit (n : Span) (z j : ℕ) : (2*field n z).testBit j = flag n (j-5:ℤ) z := by
  rw [show 2*field n z = 2^1*field n z by rfl,Nat.testBit_two_pow_mul,SecondBits.field_bit]
  rcases j with _|j
  · simp [flag]
  simp [show (j:ℤ)-4 = (j:ℤ)+1-5 by omega]

theorem ink_bit (n : Span) (w v k z j : ℕ) (p : j < height n+10) :
    (ink n w v k z).testBit j = pixel n z (sign w v k) j := by
  rw [ink,Nat.testBit_xor,field_bit,pixel]
  cases h : sign w v k <;> simp [Nat.testBit_two_pow_sub_one,p]

theorem count_turns (m x y z : ℕ) (h : m ≤ 24) :
    turn m x y z = ∑ j ∈ range m, isolated (x.testBit j) (y.testBit j) (z.testBit j) := by
  simp only [turn,pop_value _ _ h,sumBits,Nat.testBit_and,Nat.testBit_xor,isolated]

theorem count_same (m x y z : ℕ) (h : m ≤ 24) :
    mono m x y z = ∑ j ∈ range m, same (x.testBit j) (y.testBit j) (z.testBit j) := by
  rw [mono,pop_value _ _ h,sumBits]
  have k (a b c : Bool) :
      ((a ^^ b) || (b ^^ c)).toNat + same a b c = 1 := by
    cases a <;> cases b <;> cases c <;> decide
  simp only [Nat.testBit_or,Nat.testBit_xor]
  have e := Finset.sum_congr (s₁:=range m) (s₂:=range m) rfl
    (fun j _ => k (x.testBit j) (y.testBit j) (z.testBit j))
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at e
  omega

theorem count_square (m x y r : ℕ) (h : m ≤ 24) :
    square m x y r = ∑ j ∈ range m, gap (x.testBit j) (y.testBit j)
      (x.testBit (r+j)) (y.testBit (r+j)) := by
  simp only [square,pop_value _ _ h,sumBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
    gap,sum_add_distrib,mul_sum]

end Dipolar.SmallBits
