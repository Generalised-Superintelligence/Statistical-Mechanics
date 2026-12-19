module

public import Dipolar.SecondScan

/-!
# Correctness of the population count and the three vertical runs
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
open Dipolar.SecondScan
open Finset
namespace Dipolar.SecondBits

def sumBits (m x : ℕ) := ∑ i ∈ range m, (x.testBit i).toNat

theorem byte_check (x : ℕ) (p : x < 256) : byte x = sumBits 8 x := by
  have k : ∀ i : Fin 256, byte i = sumBits 8 i := by decide +kernel
  exact k ⟨x,p⟩

theorem truncate (x j m : ℕ) (a : m ≤ j) : sumBits m (x%2^j) = sumBits m x := by
  refine sum_congr rfl fun i hi => ?_
  simp [Nat.testBit_mod_two_pow,(mem_range.mp hi).trans_le a]

theorem byte_value (x : ℕ) : byte x = sumBits 8 x := by
  rw [← truncate x 8 8 le_rfl,show (2:ℕ)^8 = 256 by decide,← byte_check _ (Nat.mod_lt _ (by decide))]
  norm_num [byte]

theorem pop_value (x m : ℕ) (b : m ≤ 16) : pop m x = sumBits m x := by
  have t : pop m x = sumBits 16 (x%2^m) := by
    rw [pop,byte_value,byte_value]
    unfold sumBits
    rw [show 16 = 8+8 by rfl,sum_range_add]
    simp only [Nat.testBit_shiftRight]
  rw [t,← truncate x m m le_rfl]
  exact (sum_subset (range_mono b) (fun i _ h => by
    simp [Nat.testBit_mod_two_pow,show ¬ i < m by simpa using h])).symm

def stripe (a : ℕ) (c : Bool) := (2^a-1)*c.toNat

theorem stripe_lt (a : ℕ) (c : Bool) : stripe a c < 2^a := by
  have k : 0 < 2^a := by positivity
  cases c <;> simp [stripe]

theorem stripe_bit (a j : ℕ) (c : Bool) :
    (stripe a c).testBit j = if j < a then c else false := by
  cases c <;> simp [stripe,Nat.testBit_two_pow_sub_one]

theorem field_bit (n : Span) (z j : ℕ) : (field n z).testBit j = flag n (j-4:ℤ) z := by
  let a := stripe n.a (bit z 0)
  let b := stripe n.b (bit z 1)
  let c := stripe n.c (bit z 2)
  change (2^4 * (a + 2^n.a * (b + 2^n.b*c))).testBit j = _
  rw [Nat.testBit_two_pow_mul,Nat.add_comm a,Nat.testBit_two_pow_mul_add _ (stripe_lt n.a _),
      Nat.add_comm b,Nat.testBit_two_pow_mul_add _ (stripe_lt n.b _)]
  simp only [c,stripe_bit,flag]
  by_cases h : j ≥ 4
  · simp only [h,decide_true,Bool.true_and]
    split_ifs <;> first | rfl | omega
  simp [h,show (j:ℤ)-4 < 0 by omega]

theorem ink_bit (n : Span) (w v k z j : ℕ) (p : j < height n+8) :
    (ink n w v k z).testBit j = pixel n z (sign w v k) j := by
  rw [ink,Nat.testBit_xor,field_bit,pixel]
  cases h : sign w v k <;> simp [Nat.testBit_two_pow_sub_one,p]

end Dipolar.SecondBits
