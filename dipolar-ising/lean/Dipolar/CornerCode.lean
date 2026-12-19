module

public import Dipolar.CornerCore

/-!
# A sufficient coefficient test for a part of the Fourier square

The left and right arguments of the trigonometric estimate are
encoded with the same denominator. A successful integer test implies
the corresponding inequality at every point of the chart.
-/

@[expose] public section
noncomputable section
open Real Dipolar.Homogeneous Dipolar.Packed Dipolar.EdgeIntervals
open Dipolar.CornerRows Dipolar.CornerCore
open Dipolar.SecondPolynomial (X)

namespace Dipolar.CornerCode

def angle (d p q : Code) (outer : Bool) :=
  if outer then lit 205000 * ((lit 2*d-p)*(lit 2*d-q)) -
    lit 650000*((p+q-lit 2*d)*d)
  else lit 205000*(p*q)

def fixedCode (d p q r : Code) (outer : Bool) (h g f : ℕ) :=
  pad d 2 (deg h) (angle d p q outer - lit 2000*(p*q)) +
    pad d (2*h+1) (deg h) (lit g*node d r h) - lit f*(node d p h*node d q h)

def test (k m : ℕ) (d p q r : Code) (outer : Bool) (h g f : ℕ) (z : Table) : Bool :=
  pass k m (fixedCode d p q r outer h g f + rows k m d p q r h z (2*h))

variable {s : Chart} {p q r : Code} {x y u : ℝ} {h b : ℕ} {z : Table}

theorem two (s : Chart) : At s 1 (lit 2*s.den) 2 := by
  have a : At s 1 s.den 1 := by rw [At,pow_one,mul_one];exact s.eval
  simpa only [mul_one,Nat.cast_ofNat] using a.times 2

theorem angular_code (i : At s 1 p (X x)) (j : At s 1 q (X y)) (o : Bool) :
    At s 2 (angle s.den p q o) (angular o (X x) (X y)) := by
  cases o
  · have e := (i.mul j).times 205000
    rw [Nat.cast_ofNat] at e
    exact e
  · have a := (((two s).sub i).mul ((two s).sub j)).times 205000
    have d : At s 1 s.den 1 := by rw [At,pow_one,mul_one];exact s.eval
    have c := ((((i.add j).sub (two s)).mul d).times 650000)
    rw [Nat.cast_ofNat] at a
    rw [Nat.cast_ofNat,mul_one] at c
    exact a.sub c

theorem fixed_code (i : At s 1 p (X x)) (j : At s 1 q (X y)) (t : At s 1 r (X u))
    (o : Bool) (h g f : ℕ) :
    At s (deg h) (fixedCode s.den p q r o h g f) (fixed h o g f x y u) := by
  have a := (i.mul j).times 2000
  rw [Nat.cast_ofNat] at a
  have w₁ : 2 ≤ deg h := by unfold deg;omega
  have w₂ : 2*h+1 ≤ deg h := by unfold deg;omega
  have c := ((i.node h).mul (j.node h)).times f
  rw [show 2*h+1+(2*h+1) = deg h by unfold deg;omega] at c
  exact ((((angular_code i j o).sub a).pad w₁).add (((t.node h).times g).pad w₂)).sub c

theorem sound (i : At s 1 p (X x)) (j : At s 1 q (X y)) (t : At s 1 r (X u))
    (v : Verified h z b) {o : Bool} {g f : ℕ}
    (c : test s.k s.m s.den p q r o h g f z = true) : Enough h g f o x y u := by
  have a := fixed_code i j t o h g f
  unfold At at a
  have e := (a.bound.add (complete i j t v)).nonneg s.first s.second c
  rw [← mul_add] at e
  exact nonneg_of_mul_nonneg_right e (pow_pos s.positive _)

end Dipolar.CornerCode
