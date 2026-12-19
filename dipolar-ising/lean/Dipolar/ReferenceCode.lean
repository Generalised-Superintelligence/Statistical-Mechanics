module

public import Dipolar.WindowProfile
public import Dipolar.Reciprocal

/-!
# Integer arithmetic for the reference mesh

The common length denominator is 193 × 256. A single signed moment
per even degree suffices for all three radial terms. The triangular
cost separates into products of one-variable polynomials.

The radial series stops at degree 34 and the two factors in the
triangular cost at 32 and 16. Clearing 96! accounts for products of
two factorial denominators. A stride of 35 separates the two axes.
-/

@[expose] public section
open Dipolar.Packed Dipolar.WindowProfile
open Dipolar.Reciprocal (poly)

namespace Dipolar.ReferenceCode

def M := 49408
def siteNum (i : ℕ) := 512*(i+1)
def mateNum (i : ℕ) := 2*M-siteNum i
def legA (i r : ℕ) := M-384*(i+1)-193*r
def legB (i r : ℕ) := M-128*(i+1)+193*r
def unit := 100000*M^8
def lo (i : ℕ) :=
   lit (2*unit) - lit (M*(siteNum i)^2)*poly (lit M) (lit (siteNum i)) Dipolar.WideProfile.f
def hi (i : ℕ) := poly (lit M) (lit (siteNum i)) Dipolar.WideProfile.b
def accum (f : ℕ → Code) : ℕ → Code
  | 0 => 0
  | i+1 => accum f i + f i

def common := Nat.factorial 96*M^96
def moment (j : ℕ) := accum (fun i =>
  lo i * lit (M^2*(siteNum i)^(2*j-2)) + hi i * lit ((mateNum i)^(2*j))) 96

def rcoef (j : ℕ) := lit (Nat.factorial 96 / Nat.factorial (2*j) * M^(96-2*j)) * moment j
def tcoef (L a j : ℕ) :=
  lit (Nat.factorial (2*L) / Nat.factorial (2*j) * M^(2*L-2*j)* a^(2*j))
def series (c : ℕ → Code) (d x : Code) (L : ℕ) : ℕ → Code
  | 0 => 0
  | 1 => c L
  | k+2 => c (L-(k+1)) * d^(k+1) - x * series c d x L (k+1)
def phase (c : ℕ → Code) (d x : Code) (L : ℕ) := x * series c d x L L
def delta (d x : Code) (L a : ℕ) := phase (tcoef L a) d x L
def radial (d x y : Code) := phase rcoef d x 34 + phase rcoef d y 34 - phase rcoef d (x+y) 34
def triangle (r : ℕ) (dx dy x y : Code) (i : ℕ) :=
  let f := delta dx x 32
  let g := delta dy y 16
  hi i * (f (legA i r) * g (mateNum i) + f (mateNum i) * g (legA i r) + f (legB i r) * g (legB i r))
def side (r : ℕ) (dy y : Code) (i : ℕ) :=
  let g := delta dy y 16
  hi i * (g (legA i r) + g (mateNum i) + g (legB i r))
def bill (q : Zone) (r : ℕ) (dx dy x y : Code) :=
  match q with
  | .near => lit ((Nat.factorial 96) / (Nat.factorial 64*Nat.factorial 32)) *
     (dx^2 * dy^18 * accum (triangle r dx dy x y) 96)
  | .side => lit (2*(Nat.factorial 96 / Nat.factorial 32) * M^64) *
     (dx^34 * dy^18 * accum (side r dy y) 96)
  | .high => lit (8*common) * ((dx*dy)^34 * accum hi 96)
def want : Zone → ℕ
  | .near => 448
  | .side => 97
  | .high => 202
def bits := 2400
def stride := 35
def check (q : Zone) (r : ℕ) :=
  let u := left bits
  let v := right bits stride
  let dx := 1+u
  let dy := 1+v
  let x := lit (lowX q) + lit (topX q)*u
  let y := lit (lowY q) + 10*v
  let a := radial (dx*dy) (x*dy) (y*dx)
  let b := bill q r dx dy x y
  let c := lit (193*want q*M^8*common) * (x*y*(dx*dy)^33)
  pass bits stride (2*(a-b)-c)

end Dipolar.ReferenceCode
