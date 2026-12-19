module

public import Dipolar.SecondBits

/-!
# The bit operations count exactly the local tests
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
open Dipolar.SecondScan
open Finset
open Dipolar.SecondBits
namespace Dipolar.SecondCounting

def isolated (a b c : Bool) := ((a ^^ b) && (b ^^ c)).toNat
def same (a b c : Bool) := (!((a ^^ b) || (b ^^ c))).toNat
def gap (a b c d : Bool) :=
  ((a ^^ c) ^^ (b ^^ d)).toNat + 4 * ((a ^^ b) && (a ^^ c) && (b ^^ d)).toNat

def both (a b c d e f : Bool) := same a b c + same d e f

theorem count_turns (m x y z : ℕ) (h : m ≤ 16) :
    turns m x y z = ∑ j ∈ range m, isolated (x.testBit j) (y.testBit j) (z.testBit j) := by
  simp only [turns,pop_value _ _ h,sumBits,Nat.testBit_and,Nat.testBit_xor,isolated]

theorem count_same (m x y z : ℕ) (h : m ≤ 16) :
    monoCount m x y z = ∑ j ∈ range m, same (x.testBit j) (y.testBit j) (z.testBit j) := by
  rw [monoCount,pop_value _ _ h,sumBits]
  have k (a b c : Bool) :
      ((a ^^ b) || (b ^^ c)).toNat + same a b c = 1 := by
    cases a <;> cases b <;> cases c <;> decide
  simp only [Nat.testBit_or,Nat.testBit_xor]
  have e := Finset.sum_congr (s₁:=range m) (s₂:=range m) rfl
    (fun j _ => k (x.testBit j) (y.testBit j) (z.testBit j))
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at e
  omega

theorem count_square (m x y : ℕ) (h : m ≤ 16) :
    square m x y = ∑ j ∈ range m, gap (x.testBit j) (y.testBit j)
      (x.testBit (1+j)) (y.testBit (1+j)) := by
  simp only [square,pop_value _ _ h,sumBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
    gap,sum_add_distrib,mul_sum]

theorem count_pair (m i x y z : ℕ) (h : m ≤ 16) :
    pair m i x y z = ∑ j ∈ range m,
      both (x.testBit j) (y.testBit (i+2+j)) (z.testBit (i+j)) (x.testBit (i+2+j))
        (y.testBit j) (z.testBit (2+j)) := by
  simp only [pair,count_same _ _ _ _ h,Nat.testBit_shiftRight,both,sum_add_distrib]

def paint (n : Span) (w v k z j : ℕ) := (ink n w v k z).testBit j

def prism (n : Span) (w v i a b c d j : ℕ) :=
  let x := paint n w v (i+2) a
  let y := paint n w v 2 b
  let z := paint n w v 0 d
  let r := paint n w v i c
  both (x j) (y (i+2+j)) (z (i+j)) (x (i+2+j)) (y j) (z (2+j)) +
    both (z j) (r (i+2+j)) (x (i+j)) (z (i+2+j)) (r j) (x (2+j))

def tile (n : Span) (w : ℕ) (u : State) (e j : ℕ) :=
  let x := paint n w u.v 2 u.c
  let y := paint n w u.v 1 u.d
  let z := paint n w u.v 0 e
  225*gap (y j) (z j) (y (1+j)) (z (1+j)) +
    390*(isolated (x j) (y j) (z j) + isolated (z j) (z (1+j)) (z (2+j))) +
    44*prism n w u.v 1 u.b u.c u.d e j + 15*prism n w u.v 2 u.a u.c u.c e j

theorem size {n : Span} (q : SecondLevels.short n) : height n+4 ≤ 16 := by
  unfold SecondLevels.short at q
  unfold height
  omega

theorem count (n : Span) (q : SecondLevels.short n) (w : ℕ) (u : State) (e : ℕ) :
    charge n w u e = ∑ j ∈ range (height n+4), tile n w u e j := by
  have h := size q
  simp only [charge,base,triangle,show ((1:ℕ) == 1) = true by decide,
    show ((2:ℕ) == 1) = false by decide,ite_true,Bool.false_eq_true,ite_false,
    count_square _ _ _ h,count_pair _ _ _ _ _ h,count_turns _ _ _ _ h,
    Nat.testBit_shiftRight,tile,prism,paint,mul_add,sum_add_distrib,mul_sum]

end Dipolar.SecondCounting
