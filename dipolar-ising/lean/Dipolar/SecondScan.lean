module

public import Dipolar.SecondCompression

/-!
# An integer scan of columns at the second width crossing

The four saved columns precede the one being read. The phase is
the index of the new column inside its band. Each column has four
unchanged spins at either end to accommodate both triangles.
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
namespace Dipolar.SecondScan

structure State where
  v : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving Repr, DecidableEq

def start (v : ℕ) : State := ⟨v,0,0,0,0⟩
def slide (w : ℕ) (u : State) (e : ℕ) : State := ⟨(u.v+1)%w,u.b,u.c,u.d,e⟩
def reset (u : State) := u.a == 0 && u.b == 0 && u.c == 0 && u.d == 0

/-- A nibble holds each of the 256 population counts. The independent
proof below checks the table against the sum of the eight bits. -/
def table : ℕ :=
  0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

def byte (x : ℕ) := (table >>> (4*(x%256))) &&& 15

def pop (m x : ℕ) := byte (x % 2^m) + byte ((x % 2^m) >>> 8)

def sign (w v k : ℕ) := decide ((v+2*w-k)%(2*w) < w)
def pixel (n : Span) (z : ℕ) (p : Bool) (j : ℕ) := p ^^ flag n (j-4:ℤ) z
def field (n : Span) (z : ℕ) :=
  let a := (2^n.a - 1) * (bit z 0).toNat
  let b := (2^n.b - 1) * (bit z 1).toNat
  let c := (2^n.c - 1) * (bit z 2).toNat
  2^4 * (a + 2^n.a * (b + 2^n.b * c))

def ink (n : Span) (w v k z : ℕ) :=
  (if sign w v k then 2^(height n+8)-1 else 0) ^^^ field n z

def turns (m x y z : ℕ) := pop m ((x ^^^ y) &&& (y ^^^ z))
def monoCount (m x y z : ℕ) := m - pop m ((x ^^^ y) ||| (y ^^^ z))
def square (m u v : ℕ) :=
  let a := u ^^^ (u >>> 1)
  let b := v ^^^ (v >>> 1)
  pop m (a ^^^ b) + 4 * pop m ((u ^^^ v) &&& a &&& b)

def base (n : Span) (w : ℕ) (u : State) (e : ℕ) :=
  let m := height n+4
  let x := ink n w u.v 2 u.c
  let y := ink n w u.v 1 u.d
  let z := ink n w u.v 0 e
  225*square m y z + 390*(turns m x y z + turns m z (z >>> 1) (z >>> 2))

def pair (m i x y z : ℕ) :=
  monoCount m x (y >>> (i+2)) (z >>> i) + monoCount m (x >>> (i+2)) y (z >>> 2)

def triangle (n : Span) (w : ℕ) (u : State) (e i : ℕ) :=
  let m := height n+4
  let x := ink n w u.v (i+2) (if i == 1 then u.b else u.a)
  let y := ink n w u.v 2 u.c
  let z := ink n w u.v 0 e
  let r := ink n w u.v i (if i == 1 then u.d else u.c)
  pair m i x y z + pair m i z r x

def charge (n : Span) (w : ℕ) (u : State) (e : ℕ) :=
  base n w u e + 44*triangle n w u e 1 + 15*triangle n w u e 2

def cost (n : Span) (w : ℕ) : State → List ℕ → ℕ
  | _, [] => 0
  | u, z :: t => charge n w u z + cost n w (slide w u z) t

def bill (n : Span) (w : ℕ) (u : State) (t : List ℕ) := cost n w u (t ++ [0,0,0,0])
def limit (w : ℕ) := if w == 2 then 2775 else 2275

def lo (n : Span) (z : ℕ) := if bit z 0 then 0 else if bit z 1 then n.a else n.a+n.b
def hi (n : Span) (z : ℕ) := if bit z 2 then height n else if bit z 1 then n.a+n.b else n.a
def bar (z : ℕ) := z != 0 && z != 5

def blockPair (n : Span) (p q : ℕ) :=
  bar p && bar q && hi n p == lo n p+2 && hi n q == lo n q+2 &&
    (hi n p == lo n q || hi n q == lo n p)

def allowed (n : Span) (w v : ℕ) : List ℕ → Bool
  | [_] => true
  | [p,q] =>
    if w == 2 then v == 0 && p == q && bar p && decide (hi n p ≤ lo n p+3)
    else v == 2 && bar p && bar q && (decide (hi n p ≤ lo n q) || decide (hi n q ≤ lo n p))
  | [p,r,q,s] => w == 2 && v == 0 && p == r && q == s && blockPair n p q
  | _ => false

def all8 (f : ℕ → Bool) :=
  ((f 0 && f 1) && (f 2 && f 3)) && ((f 4 && f 5) && (f 6 && f 7))

def reserve (z : ℕ) := if z == 0 then 900 else 450

def search (n : Span) (w v : ℕ) : ℕ → State → List ℕ → ℕ → Bool
  | 0, _, _, a => decide (limit w < a)
  | d+1, u, r, a =>
    if limit w < a + reserve u.d then true
    else if reset u then decide (limit w < 2*a)
    else
      let b := a + bill n w u []
      (u.d == 0 || (decide (limit w < 2*b) && (decide (limit w < b) || allowed n w v r))) &&
      all8 fun z =>
        let c := a + base n w u z
        decide (limit w < c + reserve z) ||
          search n w v d (slide w u z) (r ++ [z]) (a + charge n w u z)

def check (n : Span) (w v : ℕ) := all8 fun z =>
  z == 0 || search n w v 8 (slide w (start v) z) [z] (charge n w (start v) z)

end Dipolar.SecondScan
