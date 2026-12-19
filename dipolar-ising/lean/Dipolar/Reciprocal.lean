module

public import Dipolar.Homogeneous

/-!
# Uniform rational enclosure of a reciprocal

The same polynomial controls every coefficient at fixed h and a
lower bound on the interpolation remainder. Substitute r = t/(1+t)
and multiply by a common power of 1+t to check both inequalities
on t ≥ 0. The supplied list is in ascending powers of r.
-/

@[expose] public section
noncomputable section
open Dipolar.Packed Dipolar.Homogeneous

namespace Dipolar.Reciprocal

def eval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::l, r => a + r * eval l r

def signed (z : ℤ) : Code := lit z.toNat - lit (-z).toNat
def poly (d x : Code) : List ℤ → Code
  | [] => 0
  | a::l => signed a * d^(l.length+1) + x * poly d x l

def denominator (h : ℕ) (r : ℝ) := HermiteWeights.scale h r * (1+r)^2
def pair (d x : Code) (i : ℕ) := (d^i + x^i)^2
def denom (d x : Code) (h : ℕ) := pair d x h * pair d x (h+1) * pair d x 1
def floor : ℕ := 9970000000
def ceil : ℕ := 10030000000

def certified (h : ℕ) (a : List ℤ) : Bool :=
  let x := left 320
  let d := 1+x
  let v := poly d x a * denom d x h * d^(48-a.length)
  let w := d^(4*h+52)
  decide (a.length ≤ 48) && pass 320 (4*h+53) (v-lit floor*w) &&
    pass 320 (4*h+53) (lit ceil*w-v)

variable {s : Chart} {p : Code} {r : ℝ} {h : ℕ} {a : List ℤ}

theorem integer (s : Chart) (z : ℤ) : Gives s.k s.m s.u s.v (signed z) z := by
  unfold signed
  convert (Gives.sub (constant z.toNat) (constant (-z).toNat)) using 1
  cases z <;> simp

theorem polynomial (e : At s 1 p r) (a : List ℤ) :
    At s a.length (poly s.den p a) (eval a r) := by
  induction a with
  | nil =>
    rw [poly,eval,List.length_nil,At,mul_zero]
    have h : Gives s.k s.m s.u s.v (lit 0) (0:ℝ) := by simpa using
      (constant 0 : Gives s.k s.m s.u s.v _ _)
    exact h
  | cons z l ih =>
    have h := (integer s z).mul (s.eval.pow (l.length+1))
    rw [mul_comm] at h
    have g : At s (l.length+1) (signed z*s.den^(l.length+1)) z := h
    have k := e.mul ih
    rw [Nat.add_comm] at k
    exact g.add k

theorem pow_at (e : At s 1 p r) (k : ℕ) : At s k (p^k) (r^k) := by
  unfold At at *
  rw [pow_one] at e
  rw [← mul_pow]
  exact e.pow _

theorem doubled (e : At s 1 p r) (k : ℕ) : At s (2*k) (pair s.den p k) ((1+r^k)^2) := by
  have a := (power s k).add (pow_at e k)
  unfold At at *
  have b := a.pow 2
  rw [mul_pow,← pow_mul,mul_comm k] at b
  exact b

theorem formula (e : At s 1 p r) (h : ℕ) :
    At s (4*h+4) (denom s.den p h) (denominator h r) := by
  have t := ((doubled e h).mul (doubled e (h+1))).mul (doubled e 1)
  rw [show 2*h+2*(h+1)+2*1=4*h+4 by omega,pow_one r] at t
  exact t

theorem bound (q : certified h a = true) (j : 0 < r) (l : r < 1) :
    (floor:ℝ) ≤ eval a r * denominator h r ∧
      eval a r * denominator h r ≤ (ceil:ℝ) := by
  let t := r/(1-r)
  have g : 0 ≤ t := div_nonneg j.le (sub_nonneg.mpr l.le)
  let s : Chart := ⟨320,4*h+53,t,0,1+t,1+left 320,g,le_rfl,by positivity,by
    have u : Gives 320 (4*h+53) t 0 (lit 1) (1:ℝ) := by simpa using
      (constant 1 : Gives 320 (4*h+53) t 0 _ _)
    exact u.add first⟩
  have e : At s 1 (left 320) r := by
    have u : s.d^1*r = t := by
      change (1+t)^1*r = t
      unfold t
      field_simp
      ring
    rw [At,u];exact first
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at q
  have v := ((polynomial e a).mul (formula e h)).mul (power s (48-a.length))
  rw [show a.length+(4*h+4)+(48-a.length)=4*h+52 by omega,mul_one] at v
  have c (i : ℕ) : At s (4*h+52) (lit i*s.den^(4*h+52)) i := by
    rw [At,mul_comm _ (i:ℝ)]
    exact Gives.mul (constant i) (s.eval.pow _)
  have u : 0 < s.d^(4*h+52) := pow_pos s.positive _
  have i := v.sub (c floor)
  have k := (c ceil).sub v
  unfold At at i k
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (i.nonneg s.first s.second q.1.2) u),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (k.nonneg s.first s.second q.2) u)⟩

end Dipolar.Reciprocal
