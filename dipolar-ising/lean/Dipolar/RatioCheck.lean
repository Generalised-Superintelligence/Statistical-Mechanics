module

public import Dipolar.Reciprocal

/-!
# Rational inequalities on the unit interval

The denominator witness stays positive at every arithmetic operation.
The final sign test is a coefficient test after clearing denominators.
-/

@[expose] public section
noncomputable section
open Dipolar.Packed Dipolar.Reciprocal

namespace Dipolar.RatioCheck

structure Pair where
  top : Code
  bot : Code

def k : ℕ := 3300
def m : ℕ := 400
def litZ (a : ℤ) : Pair := ⟨signed a,1⟩
def unitVar : Pair := ⟨left k,1+left k⟩
def neg (p : Pair) : Pair := ⟨-p.top,p.bot⟩
def add (p q : Pair) : Pair := ⟨p.top*q.bot+q.top*p.bot,p.bot*q.bot⟩
def mul (p q : Pair) : Pair := ⟨p.top*q.top,p.bot*q.bot⟩
def inv (p : Pair) : Pair := ⟨p.bot,p.top⟩

instance : Neg Pair := ⟨neg⟩
instance : Add Pair := ⟨add⟩
instance : Sub Pair := ⟨fun p q => p + -q⟩
instance : Mul Pair := ⟨mul⟩
instance : Inv Pair := ⟨inv⟩
instance : Pow Pair ℕ := ⟨fun p n => ⟨p.top^n,p.bot^n⟩⟩
instance (n : ℕ) : OfNat Pair n := ⟨litZ n⟩

def poly (x : Pair) : List ℤ → Pair
  | [] => 0
  | a::l => litZ a + x * poly x l

def positive (p : Pair) (extra : ℕ := 0) := pass k m (p.top * (1+left k)^extra)
def Holds (t : ℝ) (p : Pair) (a : ℝ) :=
  ∃ d : ℝ, 0 < d ∧ Gives k m t 0 p.bot d ∧ Gives k m t 0 p.top (d*a)

variable {p q : Pair} {t a b : ℝ} {n : ℕ}

theorem one (t : ℝ) : Gives k m t 0 1 1 := by
  simpa using! (constant 1 : Gives k m t 0 _ _)

theorem integer (t : ℝ) (z : ℤ) : Holds t (litZ z) z := by
  refine ⟨1,one_pos,one t,?_⟩
  rw [one_mul]
  change Gives k m t 0 (signed z) _
  unfold signed
  convert (Gives.sub (constant z.toNat) (constant (-z).toNat)) using 1
  cases z <;> simp

theorem nat (t : ℝ) (n : ℕ) : Holds t (litZ n) n := by
  simpa using integer t (n:ℤ)

theorem variable_at (i : 0 ≤ a) (j : a < 1) : Holds (a/(1-a)) unitVar a := by
  let t := a/(1-a)
  have ht : 0 ≤ t := div_nonneg i (sub_nonneg.mpr j.le)
  refine ⟨1+t,by positivity,(one t).add first,?_⟩
  have e : (1+t)*a = t := by unfold t;field_simp;ring
  rw [e]
  exact first

theorem Holds.neg (i : Holds t p a) : Holds t (-p) (-a) := by
  obtain ⟨d,g,h,l⟩ := i
  exact ⟨d,g,h,(mul_neg d a).symm ▸ l.neg⟩

theorem Holds.add (i : Holds t p a) (j : Holds t q b) : Holds t (p+q) (a+b) := by
  obtain ⟨d,g,h,l⟩ := i
  obtain ⟨e,f,u,v⟩ := j
  refine ⟨d*e,mul_pos g f,h.mul u,?_⟩
  rw [show d*e*(a+b) = d*a*e + e*b*d by ring]
  exact (l.mul u).add (v.mul h)

theorem Holds.sub (i : Holds t p a) (j : Holds t q b) : Holds t (p-q) (a-b) :=
  i.add j.neg

theorem Holds.mul (i : Holds t p a) (j : Holds t q b) : Holds t (p*q) (a*b) := by
  obtain ⟨d,g,h,l⟩ := i
  obtain ⟨e,f,u,v⟩ := j
  refine ⟨d*e,mul_pos g f,h.mul u,?_⟩
  rw [mul_mul_mul_comm]
  exact l.mul v

theorem Holds.inv (i : Holds t p a) (j : 0 < a) : Holds t p⁻¹ a⁻¹ := by
  obtain ⟨d,g,h,l⟩ := i
  refine ⟨d*a,mul_pos g j,l,?_⟩
  rw [mul_inv_cancel_right₀ j.ne']
  exact h

theorem Holds.pow (i : Holds t p a) (n : ℕ) : Holds t (p^n) (a^n) := by
  obtain ⟨d,g,h,l⟩ := i
  refine ⟨d^n,pow_pos g n,h.pow n,?_⟩
  rw [← mul_pow]
  exact l.pow n

theorem Holds.eval (i : Holds t p a) (l : List ℤ) :
    Holds t (RatioCheck.poly p l) (Reciprocal.eval l a) := by
  induction l with
  | nil => simpa only [Int.cast_zero] using! integer t 0
  | cons z l ih => exact (integer t z).add (i.mul ih)

theorem Holds.result (i : Holds t p a) (g : 0 ≤ t) (j : positive p n = true) : 0 ≤ a := by
  obtain ⟨d,f,_,r⟩ := i
  have h := (r.mul (((one t).add first).pow n)).nonneg g le_rfl j
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h (by positivity)) f

theorem Holds.le (i : Holds t p a) (j : Holds t q b) (g : 0 ≤ t)
    (v : positive (q-p) n = true) : a ≤ b := sub_nonneg.mp ((j.sub i).result g v)

end Dipolar.RatioCheck
