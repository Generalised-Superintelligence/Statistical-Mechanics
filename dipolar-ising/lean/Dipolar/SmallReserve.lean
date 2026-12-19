module

public import Dipolar.SmallBits
public import Dipolar.SecondReserve

/-!
# Two changes of spin at a vertical endpoint
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
open Dipolar.SecondScan (bar lo hi all8 byte field sign)
open Finset Dipolar.SmallScan Dipolar.SmallBits
open Dipolar.SecondReserve (eight)
namespace Dipolar.SmallReserve

def all5 (f : ℕ → Bool) := (f 1 && f 2) && (f 3 && f 4) && f 5
def rim (n : Span) (z : ℕ) := pop (height n+5) (2*field n z ^^^ ((2*field n z) >>> 1))

theorem five {f : ℕ → Bool} {i : ℕ} (h : all5 f = true) (p : 0 < i) (l : i ≤ 5) :
    f i = true := by
  simp only [all5,Bool.and_eq_true] at h
  interval_cases i <;> tauto

set_option maxHeartbeats 4000000 in
theorem certified :
    (all5 fun a => all5 fun b => all5 fun c =>
      all8 fun z => z == 0 || decide (2 ≤ rim ⟨a,b,c⟩ z)) = true := by decide +kernel

variable {n : Span} {h w y z : ℕ} {u : State}

theorem endpoints (p : SecondLevels.positive n) (q : short n)
    (h : z < 8) (e : z ≠ 0) : 2 ≤ rim n z := by
  have a := eight (five (five (five certified p.1 q.1) p.2.1 q.2.1) p.2.2 q.2.2) h
  simpa [e] using a

theorem mask (n : Span) (w v j : ℕ) (p : j < height n+5) (d e z : ℕ)
    (h : (d = z ∧ e = 0) ∨ (d = 0 ∧ e = z)) :
    let a := ink n w v 1 d
    let b := ink n w v 0 e
    ((2*field n z ^^^ ((2*field n z) >>> 1)).testBit j) =
      (((b ^^^ (b >>> 1)) ^^^ (a ^^^ (a >>> 1))).testBit j) := by
  simp only [Nat.testBit_xor,Nat.testBit_shiftRight,field_bit,ink_bit _ _ _ _ _ _ (by omega :
      j < height n+10),ink_bit _ _ _ _ _ _ (by omega : 1+j < height n+10),pixel]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [SecondLevels.blank] <;> generalize sign w v 1 = a <;> generalize sign w v 0 = b <;>
    cases a <;> cases b <;> simp

theorem boundary (p : SecondLevels.positive n) (q : short n) (z : ℕ)
    (l : z < 8) (g : z ≠ 0) (e : (u.e = z ∧ y = 0) ∨ (u.e = 0 ∧ y = z)) :
    2 * corner h ≤ charge n h w u y := by
  have r : rim n z =
      pop (height n+5) ((ink n w u.v 0 y ^^^ (ink n w u.v 0 y >>> 1)) ^^^
        (ink n w u.v 1 u.e ^^^ (ink n w u.v 1 u.e >>> 1))) := by
    rw [rim,pop_value _ _ (size q),pop_value _ _ (size q)]
    exact sum_congr rfl fun i t => congrArg Bool.toNat (mask n w u.v i (mem_range.mp t) _ _ z e)
  have a := endpoints p q l g
  rw [r] at a
  have b := Nat.mul_le_mul_left (corner h) a
  simp only [charge,base,square,Nat.mul_add]
  rw [Nat.mul_comm 2]
  omega

end Dipolar.SmallReserve
