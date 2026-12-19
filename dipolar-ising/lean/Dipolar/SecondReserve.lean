module

public import Dipolar.SecondCounting

/-!
# A nonzero column costs at least two jumps to enter or leave
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
open Dipolar.SecondScan
open Finset
open Dipolar.SecondBits Dipolar.SecondCounting
namespace Dipolar.SecondReserve

def all4 (f : ℕ → Bool) := (f 1 && f 2) && (f 3 && f 4)
def rim (n : Span) (z : ℕ) :=
  pop (height n+4) (field n z ^^^ (field n z >>> 1))

theorem four {f : ℕ → Bool} {i : ℕ} (h : all4 f = true) (p : 0 < i) (l : i ≤ 4) : f i = true := by
  simp only [all4,Bool.and_eq_true] at h
  interval_cases i <;> tauto

theorem eight {f : ℕ → Bool} {i : ℕ} (h : all8 f = true) (l : i < 8) : f i = true := by
  simp only [all8,Bool.and_eq_true] at h
  interval_cases i <;> tauto

set_option maxHeartbeats 2000000 in
theorem certified :
    (all4 fun a => all4 fun b => all4 fun c =>
      all8 fun z => z == 0 || decide (2 ≤ rim ⟨a,b,c⟩ z)) = true := by decide +kernel

variable {n : Span} {w x y z : ℕ} {u : State}

theorem endpoints (p : SecondLevels.positive n) (q : SecondLevels.short n)
    (h : z < 8) (e : z ≠ 0) : 2 ≤ rim n z := by
  have a := eight (four (four (four certified p.1 q.1) p.2.1 q.2.1) p.2.2 q.2.2) h
  simpa [e] using a

theorem xor (n : Span) (w v j : ℕ) (p : j < height n+4) (d e z : ℕ)
    (h : (d = z ∧ e = 0) ∨ (d = 0 ∧ e = z)) :
    let a := ink n w v 1 d
    let b := ink n w v 0 e
    ((field n z ^^^ (field n z >>> 1)).testBit j) =
      (((a ^^^ (a >>> 1)) ^^^ (b ^^^ (b >>> 1))).testBit j) := by
  simp only [Nat.testBit_xor,Nat.testBit_shiftRight,field_bit,ink_bit _ _ _ _ _ _ (by omega :
      j < height n+8),ink_bit _ _ _ _ _ _ (by omega : 1+j < height n+8),pixel]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [SecondLevels.blank] <;> generalize sign w v 1 = a <;> generalize sign w v 0 = b <;>
    cases a <;> cases b <;> simp

theorem boundary (p : SecondLevels.positive n) (q : SecondLevels.short n) (z : ℕ)
    (l : z < 8) (g : z ≠ 0) (h : (u.d = z ∧ y = 0) ∨ (u.d = 0 ∧ y = z)) :
    450 ≤ charge n w u y := by
  have r : rim n z =
      pop (height n+4) ((ink n w u.v 1 u.d ^^^ (ink n w u.v 1 u.d >>> 1)) ^^^
        (ink n w u.v 0 y ^^^ (ink n w u.v 0 y >>> 1))) := by
    rw [rim,pop_value _ _ (size q),pop_value _ _ (size q)]
    exact sum_congr rfl fun i t => congrArg Bool.toNat (xor n w u.v i (mem_range.mp t) _ _ z h)
  have a := endpoints p q l g
  rw [r] at a
  simp only [charge,base,square]
  omega

end Dipolar.SecondReserve
