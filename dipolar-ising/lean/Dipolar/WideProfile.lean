module

public import Dipolar.ScaledMoment

/-!
# Rational functions for the two coefficient profiles

The short-jump profile measures the deficit from 2/s². The long-jump
profile is a difference, with exact value zero at s = 0.
-/

@[expose] public section
noncomputable section
open Dipolar.RatioCheck Dipolar.WideScale Dipolar.ScaledMoment

namespace Dipolar.WideProfile

def mirror (y u : ℝ) := W (y+u) + W (y-u)
def deficit (s u : ℝ) :=
  4 * W (2+s) + mirror (2+s) u +
  (2 * (mirror (3+s) (u*2⁻¹) + mirror (3-s) (u*2⁻¹)) + (W (4+s) + W (4-s)))
def long (s : ℝ) := W (2-s) - W (2+s)
def f : List ℤ := [129005,-129123,147321,-82283,35118]
def b : List ℤ := [0,42999,-1353,49554,-73134,166809,-149839,64931]
def F (s : ℝ) := Reciprocal.eval f s / 100000
def B (s : ℝ) := Reciprocal.eval b s / 100000

def trCode : List ℤ → Pair → Pair
  | [], _ => 0
  | a::l, p => litZ a * (2 * (p^2)⁻¹) + trCode l (p+1)
def wc := trCode coeff
def mc (p q : Pair) := wc (p+q) + wc (p-q)
def dc (s u : Pair) :=
  4 * wc (2+s) + mc (2+s) u +
  (2 * (mc (3+s) (u*2⁻¹) + mc (3-s) (u*2⁻¹)) + (wc (4+s) + wc (4-s)))
def lc (s : Pair) := wc (2-s) - wc (2+s)

variable {t s u y : ℝ} {p q : Pair}

theorem numeral (t : ℝ) (n : ℕ) : Holds t (litZ n) n := nat t n

theorem one (t : ℝ) : Holds t 1 1 := by simpa using! nat t 1
theorem two (t : ℝ) : Holds t 2 2 := by simpa using! nat t 2
theorem three (t : ℝ) : Holds t 3 3 := by simpa using! nat t 3
theorem four (t : ℝ) : Holds t 4 4 := by simpa using! nat t 4

theorem transform (i : Holds t p y) (j : 0 < y) (l : List ℤ) :
    Holds t (trCode l p) (tr l y) := by
  induction l generalizing p y with
  | nil => simpa using! nat t 0
  | cons a l ih =>
    exact ((RatioCheck.integer t a).mul ((two t).mul ((i.pow 2).inv (by positivity)))).add
      (ih (i.add (one t)) (by linarith))

theorem reflect (i : Holds t p y) (j : Holds t q u)
    (a : 1 < y) (l : 0 ≤ u) (w : u ≤ 1) : Holds t (mc p q) (mirror y u) :=
  (transform (i.add j) (by linarith) coeff).add (transform (i.sub j) (by linarith) coeff)

theorem short_eval (i : Holds t p s) (j : Holds t q u)
    (a : 0 ≤ s) (l : s < 1) (g : 0 ≤ u) (w : u ≤ 1) : Holds t (dc p q) (deficit s u) := by
  have k := j.mul ((two t).inv (by norm_num))
  have u₀ : 0 ≤ u*2⁻¹ := by positivity
  have u₁ : u*2⁻¹ ≤ 1 := by norm_num;linarith
  exact (((four t).mul (transform ((two t).add i) (by linarith) coeff)).add
    (reflect ((two t).add i) j (by linarith) g w)).add
    (((two t).mul ((reflect ((three t).add i) k (by linarith) u₀ u₁).add
      (reflect ((three t).sub i) k (by linarith) u₀ u₁))).add
      ((transform ((four t).add i) (by linarith) coeff).add
      (transform ((four t).sub i) (by linarith) coeff)))

theorem long_eval (i : Holds t p s) (a : 0 ≤ s) (l : s < 1) : Holds t (lc p) (long s) :=
  (transform ((two t).sub i) (by linarith) coeff).sub (transform ((two t).add i) (by linarith) coeff)

end Dipolar.WideProfile
