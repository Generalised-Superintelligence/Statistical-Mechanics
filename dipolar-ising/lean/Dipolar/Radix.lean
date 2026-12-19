module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Checking many coefficient inequalities with one integer comparison

The radix is twice the guard C. Add C at every position before
subtracting the negative coefficients. Each input coefficient is
strictly below C. A guard bit survives exactly when that position
did not need a borrow, provided all earlier positions passed.

The packed calculation uses only natural numbers. The theorem below
is independent of the number of positions or the chosen bit width.
-/

@[expose] public section
open Finset
namespace Dipolar.Radix

def guard (k : ℕ) := 2^k
def base (k : ℕ) := 2^(k+1)
def mask (k n : ℕ) := guard k * ((base k^n-1)/(base k-1))
def pack (k n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * base k^i

def accepts (k n p q : ℕ) : Bool :=
  let m := mask k n
  decide (q ≤ p+m) && (decide ((p+m-q) &&& m = m))

variable {k n : ℕ} {f g : ℕ → ℕ}

theorem twice (k : ℕ) : base k = guard k + guard k := by
  rw [base,pow_succ,guard,Nat.mul_two]

theorem base_one (k : ℕ) : 1 < base k := by
  have : 0 < guard k := by unfold guard;positivity
  rw [twice];omega

theorem succ (k n : ℕ) (f : ℕ → ℕ) :
    pack k (n+1) f = base k * pack k n (fun i => f (i+1)) + f 0 := by
  rw [pack,pack,sum_range_succ',mul_sum,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem geom (k n : ℕ) :
    (base k^n-1)/(base k-1) = ∑ i ∈ range n, base k^i := by
  have u : 0 < base k-1 := Nat.sub_pos_of_lt (base_one k)
  exact Nat.div_eq_of_eq_mul_left u (geom_sum_mul_of_one_le (base_one k).le n).symm

theorem mask_succ (k n : ℕ) : mask k (n+1) = base k * mask k n + guard k := by
  rw [mask,mask,geom,geom,sum_range_succ',pow_zero,mul_add,mul_one]
  simp_rw [pow_succ,← sum_mul]
  ring

def Covers (k n d : ℕ) : Prop := ∀ i < n, d.testBit ((k+1)*i+k) = true

theorem mask_bits (k n : ℕ) : Covers k n (mask k n) := by
  induction n with
  | zero => intro i hi;omega
  | succ n ih =>
    intro i hi
    have u : guard k < 2^(k+1) := by
      rw [← show base k = 2^(k+1) by rfl,twice]
      have : 0 < guard k := by unfold guard;positivity
      omega
    rw [mask_succ,base,Nat.testBit_two_pow_mul_add _ u]
    cases i with
    | zero => simp [guard]
    | succ i =>
      rw [Nat.mul_succ,ite_eq_right (by omega),
        show (k+1)*i+(k+1)+k-(k+1)=(k+1)*i+k by omega]
      exact ih i (by omega)

theorem tail {d : ℕ} (a : Covers k (n+1) d) :
    guard k ≤ d % base k ∧ Covers k n (d / base k) := by
  have e (i : ℕ) (h : i < n+1) := a i h
  have u : 0 < base k := by unfold base;positivity
  have t := Nat.mod_lt d u
  constructor
  · have f := e 0 (by omega)
    rw [Nat.mul_zero,zero_add] at f
    have g : (d % base k).testBit k = true := by simp [base,Nat.testBit_mod_two_pow,f]
    exact le_of_not_gt fun h => by rw [Nat.testBit_lt_two_pow h] at g;contradiction
  intro i hi
  have f := e (i+1) (by omega)
  unfold base at t
  rw [← Nat.div_add_mod d (base k),Nat.mul_succ (k+1) i,base,
    Nat.testBit_two_pow_mul_add _ t,ite_eq_right (by omega),
    show (k+1)*i+(k+1)+k-(k+1)=(k+1)*i+k by omega] at f
  exact f

theorem compare (u : ∀ i < n, f i < guard k) (v : ∀ i < n, g i < guard k)
    {d : ℕ} (a : Covers k n d) (e : d + pack k n g = pack k n f + mask k n) :
    ∀ i < n, g i ≤ f i := by
  induction n generalizing d f g with
  | zero => intro i hi;omega
  | succ n ih =>
    obtain ⟨lo,hi⟩ := tail a
    have p := u 0 (by omega)
    have q := v 0 (by omega)
    have b := base_one k
    have r := Nat.mod_lt d (show 0 < base k by omega)
    let R := d/base k + pack k n (fun j => g (j+1))
    let S := pack k n (fun j => f (j+1)) + mask k n
    have h : base k * R + (d%base k - guard k + g 0) = base k * S + f 0 := by
      rw [succ,succ,mask_succ] at e
      unfold R S
      rw [mul_add,mul_add]
      have j := Nat.div_add_mod d (base k)
      omega
    have l : d%base k - guard k + g 0 < base k := by have := twice k;omega
    have m : f 0 < base k := by have := twice k;omega
    have c := congrArg (· % base k) h
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt m] at c
    have t : R = S := Nat.eq_of_mul_eq_mul_left (by omega : 0 < base k)
      (Nat.add_right_cancel (h.trans (by rw [c])))
    intro i fi
    cases i with
    | zero => omega
    | succ i =>
      exact ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
        (fun i j => u (i+1) (by omega)) (fun i j => v (i+1) (by omega))
        hi t i (by omega)

theorem sound (u : ∀ i < n, f i < guard k) (v : ∀ i < n, g i < guard k)
    (h : accepts k n (pack k n f) (pack k n g) = true) : ∀ i < n, g i ≤ f i := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  apply compare u v _ (Nat.sub_add_cancel h.1)
  intro i hi
  have t := congrArg (fun z : ℕ => z.testBit ((k+1)*i+k)) h.2
  simpa only [Nat.testBit_and,mask_bits k n i hi,Bool.and_true] using t

end Dipolar.Radix
