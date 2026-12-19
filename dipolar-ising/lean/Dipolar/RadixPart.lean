module

public import Dipolar.Radix

/-!
# Coefficientwise positive part

The surviving guard bits select whole digits. This removes coefficient
cancellation before applying an interval bound to an unknown multiplier.
-/

@[expose] public section
open Dipolar.Radix

namespace Dipolar.RadixPart

def select (k m d : ℕ) := (d &&& m) / Radix.guard k * (Radix.guard k-1)
def pos (k n p q : ℕ) :=
  let d := p + mask k n - q
  d &&& select k (mask k n) d

variable {k a b u v n : ℕ}

theorem pair (i : a < base k) (j : b < base k) :
    ((base k * u + a) &&& (base k * v + b)) =
      base k * (u &&& v) + (a &&& b) := by
  apply Nat.eq_of_testBit_eq
  have h : (a &&& b) < base k := lt_of_le_of_lt Nat.and_le_left i
  unfold base at *
  intro m
  simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ i,Nat.testBit_two_pow_mul_add _ j,
    Nat.testBit_two_pow_mul_add _ h]
  split <;> simp

theorem low (i : a < Radix.guard k) : a &&& Radix.guard k = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases p : j = k
  · subst j
    simp [Nat.testBit_and,Nat.testBit_lt_two_pow i]
  · simp [Nat.testBit_and,Radix.guard,Ne.symm p]

theorem high (i : a < Radix.guard k) : (Radix.guard k+a) &&& Radix.guard k = Radix.guard k := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases p : j = k
  · subst j
    unfold Radix.guard at *
    rw [Nat.testBit_and,← mul_one (2^k),Nat.testBit_two_pow_mul_add _ i]
    simp
  · simp [Nat.testBit_and,Radix.guard,Ne.symm p]

theorem positive (k : ℕ) : 0 < Radix.guard k := by unfold Radix.guard;positivity

theorem digit (i : a < Radix.guard k) (j : b < Radix.guard k) :
    (a+Radix.guard k-b) &&& Radix.guard k = if b ≤ a then Radix.guard k else 0 := by
  split
  · rw [show a+Radix.guard k-b = Radix.guard k+(a-b) by omega,high (by omega)]
  · exact low (by omega)

theorem mask_div (k n w : ℕ) : Radix.guard k ∣ w &&& mask k n := by
  induction n generalizing w with
  | zero => simp [mask]
  | succ n ih =>
    have e := Nat.mod_lt w (by have := base_one k;omega : 0 < base k)
    rw [← Nat.div_add_mod w (base k),mask_succ,pair e (by rw [twice];have := positive k;omega)]
    apply Nat.dvd_add (dvd_mul_of_dvd_right (ih _) _)
    apply Nat.dvd_of_mod_eq_zero
    rw [Radix.guard,← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self,Nat.and_zero]

theorem code_step (i : a < Radix.guard k) (j : b < Radix.guard k) (u n : ℕ) :
    select k (mask k (n+1)) (base k*u+(a+Radix.guard k-b)) =
      base k * select k (mask k n) u + if b ≤ a then Radix.guard k-1 else 0 := by
  have q := positive k
  have z := twice k
  have e := mask_div k n u
  unfold select
  rw [mask_succ,pair (by omega) (by omega),digit i j]
  split
  · rw [Nat.add_div_right _ q,Nat.mul_div_assoc _ e,add_mul,one_mul,mul_assoc]
  · rw [add_zero,Nat.mul_div_assoc _ e,mul_assoc,add_zero]

theorem filter_digit (i : a < Radix.guard k) :
    ((a+Radix.guard k-b) &&& (if b ≤ a then Radix.guard k-1 else 0)) = a-b := by
  split
  · rw [Radix.guard,Nat.and_two_pow_sub_one_eq_mod,
      show a+2^k-b = (a-b)+2^k*1 by unfold Radix.guard at *;omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold Radix.guard at *;omega)]
  · rw [Nat.and_zero,Nat.sub_eq_zero_of_le (by omega)]

theorem no_borrow {g : ℕ → ℕ} (i : ∀ a < n, g a < Radix.guard k) :
    pack k n g ≤ mask k n := by
  induction n generalizing g with
  | zero => simp [pack]
  | succ n ih =>
    rw [succ,mask_succ]
    exact add_le_add (Nat.mul_le_mul_left _ (ih fun j u => i (j+1) (by omega))) (i _ (by omega)).le

theorem correct {f g : ℕ → ℕ} (i : ∀ a < n, f a < Radix.guard k)
    (j : ∀ a < n, g a < Radix.guard k) :
    pos k n (pack k n f) (pack k n g) = pack k n (fun a => f a - g a) := by
  induction n generalizing f g with
  | zero => simp [pack,pos,mask]
  | succ n ih =>
    let F := fun a => f (a+1)
    let G := fun a => g (a+1)
    have l : ∀ a < n, F a < Radix.guard k := fun a t => i _ (by omega)
    have r : ∀ a < n, G a < Radix.guard k := fun a t => j _ (by omega)
    have p := i 0 (by omega)
    have q := j 0 (by omega)
    let d := pack k n F + mask k n - pack k n G
    have s : pack k (n+1) f + mask k (n+1) - pack k (n+1) g =
        base k*d + (f 0+Radix.guard k-g 0) := by
      rw [succ,succ,mask_succ]
      have a := no_borrow r
      have b := Nat.mul_le_mul_left (base k) a
      unfold d
      rw [Nat.mul_sub,mul_add]
      unfold F G at *
      omega
    have a := twice k
    have b := positive k
    rw [pos,s,code_step p q,pair (by omega) (by split <;> omega),filter_digit p,succ]
    exact congrArg (fun z => base k*z+(f 0-g 0)) (ih l r)

end Dipolar.RadixPart
