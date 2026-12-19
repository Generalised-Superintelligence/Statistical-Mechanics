module

public import Mathlib.Tactic.NoncommRing

/-!
# Change of weight and transport of a commutator
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Lattice.TiltAlgebra

variable {R : Type*} [Ring R] {P B V D S E A C T : R}

/-- V is the resolvent before multiplication by the two endpoint weights. -/
structure Resolves (P B V : R) : Prop where
  left : V+P*B*V=P
  right : V+V*B*P=P

def tilt (D V : R) := D*V*D
def front (D V B : R) := D*(1-V*B)
def back (D V B : R) := (1-B*V)*D
def bracket (S P : R) := S*P-P*S

theorem first (h : Resolves P B V) : (1-V*B)*P = V := by
  rw [sub_mul,one_mul,sub_eq_iff_eq_add]
  exact h.right.symm

theorem last (h : Resolves P B V) : P*(1-B*V) = V := by
  rw [mul_sub,mul_one,← mul_assoc,sub_eq_iff_eq_add]
  exact h.left.symm

theorem inv (h : Resolves P B V) : (1+B*P)*(1-B*V) = 1 := by
  rw [add_mul,one_mul,mul_assoc B,last h,sub_add_cancel]

theorem push (h : Resolves P B V) (c : Commute S B) :
    bracket S V = (1-V*B)*bracket S P*(1-B*V) := by
  rw [bracket,bracket,mul_sub (1-V*B) (S*P),sub_mul _ _ (1-B*V),← mul_assoc (1-V*B) P,first h,
    mul_assoc (1-V*B) (S*P),mul_assoc S P,last h]
  rw [sub_mul,one_mul,mul_sub,mul_one,← mul_assoc (V*S) B V,mul_assoc V S B,c.eq]
  noncomm_ring

theorem change (h : Resolves P B V) (c : Commute S B) (e : Commute S D) :
    bracket S (tilt D V) = front D V B*bracket S P*back D V B := by
  have z : bracket S (tilt D V) = D*bracket S V*D := by
    rw [tilt,bracket,bracket,← mul_assoc S,← mul_assoc S,e.eq,mul_assoc (D*V) D S,congrArg (fun a => D*V*a) e.eq.symm]
    noncomm_ring
  rw [z,push h c,front,back]
  simp only [mul_assoc]

theorem from_factor (h : Resolves P B V) (j : D*E=1) (k : E*D=1) :
    (E*(1+B*P))*back D V B = 1 ∧ tilt D V*(E*(1+B*P))=D*P := by
  constructor
  · rw [back,mul_assoc,← mul_assoc (1+B*P),inv h,one_mul,k]
  · rw [tilt,← mul_assoc,mul_assoc (D*V),j,mul_one,mul_assoc,mul_add V,mul_one,← mul_assoc V,h.right]

theorem compare (h : Resolves P B V) (k : Resolves P A T) (e : E*C=1) :
    front D V B = (front D V (B-A)*E)*front C T A := by
  have q : (1-V*(B-A))*(1-T*A) = 1-V*B := by
    rw [mul_sub V B A,sub_sub_eq_add_sub]
    have y : (1-V*B)*T = V-V*A*T := by
      calc
        _ = (1-V*B)*(P-P*A*T) := by rw [show P-P*A*T=T from sub_eq_iff_eq_add.mpr k.left.symm]
        _ = _ := by rw [mul_sub,← mul_assoc (1-V*B),← mul_assoc (1-V*B),first h]
    have z : (1-V*B)+V*A = 1+V*A-V*B := by abel
    rw [← z,add_mul,mul_sub,← mul_assoc (1-V*B),y]
    noncomm_ring
  rw [front,front,front,mul_assoc _ E,← mul_assoc E,e,one_mul,mul_assoc,q]

theorem compare_back (h : Resolves P B V) (k : Resolves P A T) (e : C*E=1) :
    back D V B = back C T A*(E*back D V (B-A)) := by
  have q : (1-A*T)*(1-(B-A)*V) = 1-B*V := by
    have y : T*(1-B*V) = V-T*A*V := by
      calc
        _ = (P-T*A*P)*(1-B*V) := by rw [show P-T*A*P=T from sub_eq_iff_eq_add.mpr k.right.symm]
        _ = _ := by rw [sub_mul,mul_assoc (T*A),last h]
    have z : 1-(B-A)*V = (1-B*V)+A*V := by noncomm_ring
    rw [z,mul_add,sub_mul,mul_assoc A T,y]
    noncomm_ring
  rw [back,back,back,← mul_assoc _ E,mul_assoc (1-A*T),e,mul_one,← mul_assoc,q]

#print axioms change
#print axioms compare

end Lattice.TiltAlgebra
