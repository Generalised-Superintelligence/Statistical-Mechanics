module

public import Dipolar.PackedRange
public import Dipolar.StripeContact

/-!
# Homogeneous cosine recurrence

All three cosine coordinates use a common denominator. At degree n
we retain n copies of this denominator, so coefficient extraction
requires no divisions. The recurrence follows from cosine addition.
-/

@[expose] public section
noncomputable section
open Real Dipolar.Packed Dipolar.EdgeSeries Dipolar.StripeContact Dipolar.HermiteEdge

namespace Dipolar.Homogeneous

structure Chart where
  k : ℕ
  m : ℕ
  u : ℝ
  v : ℝ
  d : ℝ
  den : Code
  first : 0 ≤ u
  second : 0 ≤ v
  positive : 0 < d
  eval : Gives k m u v den d

def At (s : Chart) (n : ℕ) (p : Code) (a : ℝ) := Gives s.k s.m s.u s.v p (s.d^n*a)
def pad (d : Code) (n N : ℕ) (p : Code) := d^(N-n)*p
def pair (d x : Code) : ℕ → Code × Code
  | 0 => (1,d-x)
  | n+1 =>
    let prev := pair d x n
    (prev.2,2*(d-x)*prev.2 - d^2*prev.1)
def wave (d x : Code) (n : ℕ) := (pair d x n).1
def diff (d x : Code) (n : ℕ) := d^n - wave d x n
def node (d x : Code) (h : ℕ) := (d^h + wave d x h) * (d^(h+1) + wave d x (h+1))

variable {s : Chart} {n j N : ℕ} {p q : Code} {a b : ℝ}

theorem At.add (u : At s n p a) (v : At s n q b) : At s n (p+q) (a+b) := by
  rw [At,mul_add]
  exact Gives.add u v

theorem At.sub (u : At s n p a) (v : At s n q b) : At s n (p-q) (a-b) := by
  rw [At,mul_sub]
  exact Gives.sub u v

theorem At.mul (u : At s n p a) (v : At s j q b) : At s (n+j) (p*q) (a*b) := by
  rw [At,pow_add,mul_mul_mul_comm]
  exact Gives.mul u v

theorem At.times (u : At s n p a) (j : ℕ) : At s n (lit j*p) (j*a) := by
  rw [At,mul_left_comm]
  exact Gives.mul (constant j) u

theorem At.pad (u : At s n p a) (w : n ≤ N) :
    At s N (pad s.den n N p) a := by
  have r := (s.eval.pow (N-n)).mul u
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel w] at r
  exact r

theorem power (s : Chart) (n : ℕ) : At s n (s.den^n) 1 := by
  rw [At,mul_one]
  exact s.eval.pow _

theorem cosine_zero (x : ℝ) : cosine x 0 = 1 := by simp [cosine]
theorem cosine_one (x : ℝ) : cosine x 1 = cos x := by simp [cosine]
theorem cosine_step (x : ℝ) (n : ℕ) :
    cosine x (n+2) = 2*cos x*cosine x (n+1) - cosine x n := by
  let u := ((n:ℝ)+1)*x
  have a : (n:ℝ)*x = u-x := by unfold u;ring
  have b : ((n:ℝ)+2)*x = u+x := by unfold u;ring
  unfold cosine
  push_cast
  rw [a,b,cos_add,cos_sub]
  change _ = 2*cos x*cos u - _
  ring

theorem recurrence (e : At s 1 p (1-cos a)) (n : ℕ) :
    At s n (pair s.den p n).1 (cosine a n) ∧
    At s (n+1) (pair s.den p n).2 (cosine a (n+1)) := by
  have f : At s 1 (s.den-p) (cos a) := by
    have c : At s 1 s.den 1 := by rw [At,pow_one,mul_one];exact s.eval
    simpa only [sub_sub_cancel] using c.sub e
  induction n with
  | zero =>
    rw [pair,cosine_zero,cosine_one]
    exact ⟨by
      rw [At,pow_zero,one_mul]
      have e₁ : Gives s.k s.m s.u s.v (lit 1) (1:ℝ) := by simpa using
        (constant 1 : Gives s.k s.m s.u s.v _ _)
      exact e₁,f⟩
  | succ n ih =>
    rw [pair,cosine_step]
    refine ⟨ih.2,?_⟩
    have g := ((f.times 2).mul ih.2)
    have h := (power s 2).mul ih.1
    rw [show 1+(n+1) = n+2 by omega,Nat.cast_ofNat] at g
    rw [show 2+n = n+2 by omega,one_mul] at h
    exact g.sub h

theorem At.diff (e : At s 1 p (1-cos a)) (n : ℕ) :
    At s n (diff s.den p n) (drop n a) := (power s n).sub (recurrence e n).1

theorem At.node (e : At s 1 p (1-cos a)) (h : ℕ) :
    At s (2*h+1) (node s.den p h) (nodes h a) := by
  rw [show 2*h+1=h+(h+1) by omega]
  exact ((power s h).add (recurrence e h).1).mul
    ((power s (h+1)).add (recurrence e (h+1)).1)

end Dipolar.Homogeneous
