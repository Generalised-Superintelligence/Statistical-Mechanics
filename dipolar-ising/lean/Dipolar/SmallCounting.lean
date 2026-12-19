module

public import Dipolar.SmallBits

/-!
# Additive score of a six-column window
-/

@[expose] public section
open Finset Dipolar.SmallScan Dipolar.SmallBits
open Dipolar.SecondLevels (Span flag height)
open Dipolar.SecondCounting (isolated same gap)
namespace Dipolar.SmallCounting

abbrev Pixel := ℕ → ℕ → Bool

def rectangle (g : Pixel) (k r : ℕ) := gap (g 0 0) (g k 0) (g 0 r) (g k r)

def axis (g : Pixel) (i : ℕ) :=
  isolated (g (i+1) 0) (g i 0) (g 0 0) + isolated (g 0 0) (g 0 1) (g 0 (i+1))

def triangles (g : Pixel) (i : ℕ) :=
  same (g (i+1) 0) (g i (i+1)) (g 0 1) + same (g (i+1) (i+1)) (g i 0) (g 0 i)

def bonus (h : ℕ) (g : Pixel) :=
  if h == 3 then 108296 * triangles g 3
  else if h == 4 then 71732 * triangles g 4
  else 61440 * (rectangle g 3 1 + rectangle g 1 3) +
    8534 * (rectangle g 3 2 + rectangle g 2 3)

def tile (h : ℕ) (g : Pixel) :=
  corner h * rectangle g 1 1 + ax h * axis g 1 +
    edge h * (rectangle g 1 2 + rectangle g 2 1) + inner h * rectangle g 2 2 +
    bx h * axis g 2 + cx h * axis g 3 + bonus h g

def get (u : State) (z : ℕ) : ℕ → ℕ
  | 0 => z
  | 1 => u.e
  | 2 => u.d
  | 3 => u.c
  | 4 => u.b
  | _ => u.a

def paint (n : Span) (w : ℕ) (u : State) (z j : ℕ) : Pixel :=
  fun k r => (ink n w u.v k (get u z k)).testBit (r+j)

theorem count (n : Span) (q : short n) (h w : ℕ) (u : State) (z : ℕ) :
    charge n h w u z = ∑ j ∈ range (height n+5), tile h (paint n w u z j) := by
  have d := size q
  simp only [charge,base,extra,tile,bonus]
  split_ifs <;>
    simp only [count_turns _ _ _ _ d,count_same _ _ _ _ d,count_square _ _ _ _ d,
      rectangle,axis,triangles,paint,Nat.testBit_shiftRight,mul_add,sum_add_distrib,mul_sum,
      Nat.zero_add] <;> rfl

end Dipolar.SmallCounting
