module

public import Dipolar.Reciprocal

/-!
# Exact integrals for a list of signed coefficients

Use the common denominator (320!)² rather than adding many fractions
in the checker. A separate degree inequality guarantees that each
natural-number division is exact.
-/

@[expose] public section
open Dipolar.ZeroMode Dipolar.Reciprocal

namespace Dipolar.RationalMoments

def cap : ℕ := 320
def common : ℕ := cap.factorial^2
def score : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a::l, n => a * (2*(common / (n+1)^2 : ℕ) : ℤ) + score l (n+1)

def weighted (a : List ℤ) (n : ℕ) :=
  score a n + 2*score a (n+1) + score a (n+2)

def block (a : List ℤ) (n i j : ℕ) :=
  if n < j then weighted a (i+n-1) - weighted a (i+2*j-n-1) else 0

def entry (a : List ℤ) (h n : ℕ) :=
  block a n 0 (2*h+1) + 2*block a n h (h+1) + 2*block a n (h+1) h

def radial (a : List ℤ) (h : ℕ) := 2*(score a (2*h) - score a (2*h+2))

theorem common_pos : 0 < (common:ℝ) := by unfold common;positivity

variable {f g : ℝ → ℝ} {x y : ℝ} {a : List ℤ} {n h : ℕ}

theorem sub (u : HasMoment f x) (v : HasMoment g y) :
    HasMoment (fun r => f r - g r) (x-y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using u.add (v.smul (-1))

theorem congr (u : HasMoment f x) (e : ∀ r, f r = g r) (d : x = y) : HasMoment g y := by
  rw [← funext e,← d];exact u

theorem factor (w : n+1 ≤ cap) :
    ((common / (n+1)^2 : ℕ) : ℝ) / common = 1 / ((n:ℝ)+1)^2 := by
  have t := Nat.dvd_factorial (Nat.succ_pos n) w
  have u : (n+1)^2 ∣ common := pow_dvd_pow_of_dvd t _
  have c := Nat.div_mul_cancel u
  rw [div_eq_div_iff common_pos.ne' (by positivity),one_mul]
  exact_mod_cast c

theorem shifted (w : n + a.length ≤ cap) :
    HasMoment (fun r => r^n * eval a r) ((score a n:ℝ) / common) := by
  induction a generalizing n with
  | nil => simpa only [eval,mul_zero,score,Int.cast_zero,zero_div] using constant 0
  | cons z l ih =>
    simp only [List.length_cons] at w
    have j : n+1 ≤ cap := by omega
    apply congr (((power n).smul z).add (ih (n:=n+1) (by omega)))
    · intro r
      rw [eval,pow_succ]
      ring
    · rw [score,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
        add_div,mul_div_assoc,mul_div_assoc,factor j]
      ring

theorem tilted (w : n + a.length + 2 ≤ cap) :
    HasMoment (fun r => r^n * eval a r * (1+r)^2) ((weighted a n:ℝ) / common) := by
  have t := ((shifted (n:=n) (a:=a) (by omega)).add
    ((shifted (n:=n+1) (a:=a) (by omega)).smul 2)).add (shifted (n:=n+2) (a:=a) (by omega))
  refine congr t ?_ ?_
  · intro r
    rw [pow_add,pow_add]
    ring
  · unfold weighted
    push_cast
    ring

def row (n i j : ℕ) (r : ℝ) := if n < j then r^(i+n-1) - r^(i+2*j-n-1) else 0

theorem element {i j : ℕ} (w : i+2*j+a.length+2 ≤ cap) :
    HasMoment (fun r => row n i j r * eval a r * (1+r)^2) ((block a n i j:ℝ) / common) := by
  by_cases e : n < j
  · have t := sub (tilted (n:=i+n-1) (a:=a) (by omega))
      (tilted (n:=i+2*j-n-1) (a:=a) (by omega))
    refine congr t ?_ ?_
    · intro r;rw [row,ite_eq_left e];ring
    · rw [block,ite_eq_left e,Int.cast_sub,sub_div]
  · simpa only [row,block,ite_eq_right e,zero_mul,mul_zero,Int.cast_zero,zero_div] using constant 0

def terms (h n : ℕ) (r : ℝ) :=
  row n 0 (2*h+1) r + 2*row n h (h+1) r + 2*row n (h+1) h r

theorem line (n : ℕ) (w : 4*h+4+a.length ≤ cap) :
    HasMoment (fun r => terms h n r * eval a r * (1+r)^2) ((entry a h n:ℝ) / common) := by
  have t := ((element (n:=n) (i:=0) (j:=2*h+1) (a:=a) (by omega)).add
    ((element (n:=n) (i:=h) (j:=h+1) (a:=a) (by omega)).smul 2)).add
    ((element (n:=n) (i:=h+1) (j:=h) (a:=a) (by omega)).smul 2)
  refine congr t ?_ ?_
  · intro r;unfold terms;ring
  · unfold entry;push_cast;ring

theorem rest (w : 4*h+4+a.length ≤ cap) :
    HasMoment (fun r => 2*r^(2*h)*(1-r^2)*eval a r) ((radial a h:ℝ) / common) := by
  have t := (sub (shifted (n:=2*h) (a:=a) (by omega))
    (shifted (n:=2*h+2) (a:=a) (by omega))).smul 2
  refine congr t ?_ ?_
  · intro r;rw [pow_add];ring
  · unfold radial;push_cast;ring

end Dipolar.RationalMoments
