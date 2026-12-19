module

public import Dipolar.Monomials

/-!
# A small arithmetic interface for exact bivariate certificates

A code stores two evaluations, the total unsigned multiplicity and
bounds on both degrees. The signed difference is the polynomial.
The degree and multiplicity checks are part of the acceptance test.
-/

@[expose] public section
open Dipolar.Monomials Dipolar.Radix

namespace Dipolar.Packed

structure Code where
  pos : ℕ
  neg : ℕ
  size : ℕ
  dx : ℕ
  dy : ℕ
  deriving Repr

def lit (n : ℕ) : Code := ⟨n,0,n,0,0⟩
def left (k : ℕ) : Code := ⟨base k,0,1,1,0⟩
def right (k m : ℕ) : Code := ⟨base k ^ m,0,1,0,1⟩

def plus (p q : Code) : Code :=
  ⟨p.pos+q.pos,p.neg+q.neg,p.size+q.size,max p.dx q.dx,max p.dy q.dy⟩
def flip (p : Code) : Code := ⟨p.neg,p.pos,p.size,p.dx,p.dy⟩
def times (p q : Code) : Code :=
  ⟨p.pos*q.pos+p.neg*q.neg,p.pos*q.neg+p.neg*q.pos,p.size*q.size,p.dx+q.dx,p.dy+q.dy⟩
def raised (p : Code) : ℕ → Code
  | 0 => lit 1
  | n+1 => times (raised p n) p

instance : Add Code := ⟨plus⟩
instance : Neg Code := ⟨flip⟩
instance : Sub Code := ⟨fun p q => p + -q⟩
instance : Mul Code := ⟨times⟩
instance : Pow Code ℕ := ⟨raised⟩
instance (n : ℕ) : OfNat Code n := ⟨lit n⟩

def pass (k m : ℕ) (p : Code) : Bool :=
  decide (p.dx < m) && decide (p.size < guard k) &&
    accepts k (m*(p.dy+1)) p.pos p.neg

def Gives (k m : ℕ) (x y : ℝ) (p : Code) (a : ℝ) : Prop :=
  ∃ s t : Bag, box s p.dx p.dy ∧ box t p.dx p.dy ∧
    s.card+t.card ≤ p.size ∧ read k m s = p.pos ∧ read k m t = p.neg ∧
    value x y s - value x y t = a

variable {k m : ℕ} {x y a b : ℝ} {p q : Code}

theorem constant (n : ℕ) : Gives k m x y (lit n) n := by
  refine ⟨Multiset.replicate n (0,0),0,?_,by simp [box],?_,?_,?_,?_⟩
  · intro i hi
    have g := (Multiset.mem_replicate.mp hi).2
    subst i;exact ⟨le_rfl,le_rfl⟩
  all_goals simp [lit,Monomials.read,position,value,Multiset.sum_replicate]

theorem first : Gives k m x y (left k) x := by
  refine ⟨{(1,0)},0,?_,?_,?_,?_,?_,?_⟩ <;> simp [box,Monomials.read,left,position,value]

theorem second : Gives k m x y (right k m) y := by
  refine ⟨{(0,1)},0,?_,?_,?_,?_,?_,?_⟩ <;> simp [box,Monomials.read,right,position,value]

theorem Gives.add (e : Gives k m x y p a) (f : Gives k m x y q b) :
    Gives k m x y (p+q) (a+b) := by
  obtain ⟨s,t,i,j,r,u,v,rfl⟩ := e
  obtain ⟨s',t',i',j',r',u',v',rfl⟩ := f
  change Gives _ _ _ _ (plus p q) _
  refine ⟨s+s',t+t',i.add i',j.add j',?_,?_,?_,?_⟩
  · simp only [Multiset.card_add,plus];omega
  · rw [Monomials.add,u,u'];rfl
  · rw [Monomials.add,v,v'];rfl
  · rw [Monomials.plus,Monomials.plus];ring

theorem Gives.neg (e : Gives k m x y p a) : Gives k m x y (-p) (-a) := by
  obtain ⟨s,t,i,j,r,u,v,rfl⟩ := e
  exact ⟨t,s,j,i,(add_comm _ _).trans_le r,v,u,(neg_sub _ _).symm⟩

theorem Gives.sub (e : Gives k m x y p a) (f : Gives k m x y q b) :
    Gives k m x y (p-q) (a-b) := by
  rw [sub_eq_add_neg]
  exact e.add f.neg

theorem Gives.mul (e : Gives k m x y p a) (f : Gives k m x y q b) :
    Gives k m x y (p*q) (a*b) := by
  obtain ⟨s,t,i,j,r,u,v,rfl⟩ := e
  obtain ⟨s',t',i',j',r',u',v',rfl⟩ := f
  change Gives _ _ _ _ (times p q) _
  refine ⟨conv s s' + conv t t',conv s t' + conv t s',?_,?_,?_,?_,?_,?_⟩
  · simpa only [max_self,times] using (i.conv i').add (j.conv j')
  · simpa only [max_self,times] using (i.conv j').add (j.conv i')
  · simp only [Multiset.card_add,card,times]
    convert Nat.mul_le_mul r r' using 1
    ring
  · rw [Monomials.add,product,product,u,u',v,v'];rfl
  · rw [Monomials.add,product,product,u,u',v,v'];rfl
  · rw [Monomials.plus,Monomials.plus]
    simp only [Monomials.times]
    ring

theorem Gives.pow (e : Gives k m x y p a) (n : ℕ) : Gives k m x y (p^n) (a^n) := by
  change Gives _ _ _ _ (raised p n) _
  induction n with
  | zero => simpa only [Nat.cast_one,pow_zero,raised] using
      (constant 1 : Gives k m x y _ _)
  | succ n ih =>
    rw [raised,pow_succ]
    exact ih.mul e

theorem Gives.nonneg (e : Gives k m x y p a) (u : 0 ≤ x) (v : 0 ≤ y)
    (t : pass k m p = true) : 0 ≤ a := by
  obtain ⟨s,r,i,j,f,g,h,rfl⟩ := e
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq,← g,← h] at t
  exact sub_nonneg.mpr (Monomials.compare i j t.1.1
    (by have := t.1.2;omega) (by have := t.1.2;omega) t.2 u v)

end Dipolar.Packed
