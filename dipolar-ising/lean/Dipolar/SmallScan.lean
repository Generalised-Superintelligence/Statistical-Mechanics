module

public import Dipolar.SecondScan

/-!
# A finite column test for the three narrow crossings
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
open Dipolar.SecondScan (bar lo hi all8 byte field sign)
namespace Dipolar.SmallScan

structure State where
  v : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
deriving Repr, DecidableEq

def start (v : ℕ) : State := ⟨v,0,0,0,0,0⟩
def slide (w : ℕ) (u : State) (z : ℕ) : State := ⟨(u.v+1)%w,u.b,u.c,u.d,u.e,z⟩
def reset (u : State) := u.a == 0 && u.b == 0 && u.c == 0 && u.d == 0 && u.e == 0

def pop (m x : ℕ) :=
  let y := x % 2^m
  byte y + byte (y >>> 8) + byte (y >>> 16)

def ink (n : Span) (w v k z : ℕ) :=
  (if sign w v k then 2^(height n+10)-1 else 0) ^^^ (2*field n z)

def turn (m x y z : ℕ) := pop m ((x ^^^ y) &&& (y ^^^ z))
def mono (m x y z : ℕ) := m - pop m ((x ^^^ y) ||| (y ^^^ z))
def square (m u v r : ℕ) :=
  let a := u ^^^ (u >>> r)
  let b := v ^^^ (v >>> r)
  pop m (a ^^^ b) + 4 * pop m ((u ^^^ v) &&& a &&& b)

def corner (h : ℕ) := if h == 3 then 720216 else if h == 4 then 771642 else 735050
def ax (h : ℕ) := if h == 3 then 1761552 else if h == 4 then 2390380 else 2722008
def bx (h : ℕ) := if h == 3 then 172196 else if h == 4 then 664932 else 1023640
def cx (h : ℕ) := if h == 3 then 0 else if h == 4 then 2852 else 298560
def edge (h : ℕ) := if h == 3 then 45390 else if h == 4 then 101379 else 121095
def inner (h : ℕ) := if h == 3 then 6984 else if h == 4 then 43624 else 121095

def base (n : Span) (h w : ℕ) (u : State) (z : ℕ) :=
  let m := height n+5
  let x := ink n w u.v 0 z
  let y := ink n w u.v 1 u.e
  let q := ink n w u.v 2 u.d
  corner h * square m x y 1 + ax h * (turn m q y x + turn m x (x >>> 1) (x >>> 2))

def extra (h m x y q r s t : ℕ) :=
  if h == 3 then
    108296 * (mono m s (r >>> 4) (x >>> 1) + mono m (s >>> 4) r (x >>> 3))
  else if h == 4 then
    71732 * (mono m t (s >>> 5) (x >>> 1) + mono m (t >>> 5) s (x >>> 4))
  else
    61440 * (square m x r 1 + square m x y 3) +
    8534 * (square m x r 2 + square m x q 3)

def charge (n : Span) (h w : ℕ) (u : State) (z : ℕ) :=
  let m := height n+5
  let x := ink n w u.v 0 z
  let y := ink n w u.v 1 u.e
  let q := ink n w u.v 2 u.d
  let r := ink n w u.v 3 u.c
  let s := ink n w u.v 4 u.b
  let t := ink n w u.v 5 u.a
  base n h w u z + edge h * (square m x y 2 + square m x q 1) +
    inner h * square m x q 2 +
    bx h * (turn m r q x + turn m x (x >>> 1) (x >>> 3)) +
    cx h * (turn m s r x + turn m x (x >>> 1) (x >>> 4)) + extra h m x y q r s t

def cost (n : Span) (h w : ℕ) : State → List ℕ → ℕ
  | _, [] => 0
  | u, z :: t => charge n h w u z + cost n h w (slide w u z) t

def bill (n : Span) (h w : ℕ) (u : State) (t : List ℕ) := cost n h w u (t ++ [0,0,0,0,0])
def limit (h : ℕ) := if h == 3 then 7160000 else if h == 4 then 8500000 else 9770000

def adjacent (n : Span) (w v p q : ℕ) :=
  bar p && bar q && (v == 0 || v+2 == w ||
    (v+1 == w && (decide (hi n p ≤ lo n q) || decide (hi n q ≤ lo n p))))

def allowed (n : Span) (w v : ℕ) : List ℕ → Bool
  | [_] => true
  | [p,q] => adjacent n w v p q
  | [] => false
  | p::t => v == 0 && bar p && (p::t) == List.replicate w p

def reserve (h z : ℕ) := if z == 0 then 4*corner h else 2*corner h

def search (n : Span) (h w v : ℕ) : ℕ → State → List ℕ → ℕ → Bool
  | 0, _, _, a => decide (limit h < a)
  | d+1, u, r, a =>
    if limit h < a + reserve h u.e then true
    else if reset u then decide (limit h < 2*a)
    else
      let b := a + bill n h w u []
      (u.e == 0 || (decide (limit h < 2*b) && (decide (limit h < b) || allowed n w v r))) &&
      all8 fun z =>
        let c := a + base n h w u z
        decide (limit h < c + reserve h z) ||
          search n h w v d (slide w u z) (r ++ [z]) (a + charge n h w u z)

def check (n : Span) (h w v : ℕ) := all8 fun z =>
  z == 0 || search n h w v 16 (slide w (start v) z) [z] (charge n h w (start v) z)

def cap (h : ℕ) := if h == 4 then 5 else 4
def fit (h : ℕ) (n : Span) :=
  n.a ≤ cap h ∧ n.b ≤ cap h ∧ n.c ≤ cap h ∧ (h = 5 → n.b = 1 ∧ n.c = 1)

end Dipolar.SmallScan
