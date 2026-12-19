module

public import Dipolar.SecondSquare

/-!
# An integer lower sum for the angular derivative

The five entries are coefficients of degrees zero through four.
The recursion discards only terms of degree five, evaluated later
at a nonnegative argument. Rounding of the factors and rounding of
the final contributions are both downwards.
-/

@[expose] public section
namespace Dipolar.AngularTable

def N : ℕ := 800
def L : ℕ := 18
def S : ℕ := 1000000
def B : ℕ := 4*S*S
def T : ℕ := 100000000

structure Jet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
deriving DecidableEq

def zero : Jet := ⟨0,0,0,0,0⟩
def one : Jet := ⟨1,0,0,0,0⟩
def add (x y : Jet) : Jet := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e⟩
def lin (f m : ℕ) (x : Jet) : Jet :=
  ⟨f*x.a,f*x.b+m*x.a,f*x.c+m*x.b,f*x.d+m*x.c,f*x.e+m*x.d⟩
def times (d : ℕ) (x : Jet) : Jet := ⟨d*x.a,d*x.b,d*x.c,d*x.d,d*x.e⟩
def reduce (x : Jet) (d : ℕ) : Jet := ⟨x.a/d,x.b/d,x.c/d,x.d/d,x.e/d⟩

def entry (i k : ℕ) :=
  let p := i^(2*k+1)
  let q := N^(2*k+1)
  2*S*p*q / (p^2+q^2)

def F (u : ℕ) := B+3*S*u-u*u
def M (u : ℕ) := 4*u*(S+u)
def D (u : ℕ) := 4*u*u

def update (u : ℕ) (x : Jet × Jet) :=
  (add (lin (F u) (M u) x.1) (times (D u) x.2),lin (F u) (M u) x.2)

def stages (i : ℕ) : ℕ → Jet × Jet
  | 0 => (zero,one)
  | k+1 => update (entry i k) (stages i k)

def alt (j : ℕ) :=
  N^100+2*(j^16*N^84+j^64*N^36)-2*(j^4*N^96+j^36*N^64+j^100)

def root (j : ℕ) :=
  let a := N-j
  let b := N+j
  Nat.sqrt (7*a*(3*b*b+a*a)*S*S / (33*b^3))

def row (i : ℕ) :=
  reduce (times (root (i+1)*alt (i+1)^2*T) (stages i L).1) (B^L*S*N^200*(i+1))

def block (i : ℕ) : ℕ → Jet
  | 0 => zero
  | n+1 => add (block i n) (row (i+n))

end Dipolar.AngularTable
