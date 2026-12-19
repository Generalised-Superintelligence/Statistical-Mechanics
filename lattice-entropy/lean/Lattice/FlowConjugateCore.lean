module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Conjugation of a Riccati vector field by an exponential flow. -/

@[expose] public section
noncomputable section
open NormedSpace
namespace Lattice.FlowConjugate

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def transport (X : A) (t : ℝ) (P : A) : A :=
  exp (t • X) * P * exp ((-t) • X)

def riccati (f P : A) : A :=
  (1/2:ℝ) • (f*P+P*f) - P*f*P

def defect (f X P : A) : A := X*P-P*X-riccati f P

theorem exp_opposite (X : A) (t : ℝ) :
    exp (t • X) * exp ((-t) • X) = 1 := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [← exp_add_of_commute (((Commute.refl X).smul_left t).smul_right (-t)),
    ← add_smul,add_neg_cancel,zero_smul,exp_zero]

omit [CompleteSpace A] in
theorem transport_zero (X P : A) : transport X 0 P = P := by
  simp [transport,exp_zero]

theorem transport_fixed {X P : A} (h : Commute X P) (t : ℝ) :
    transport X t P = P := by
  rw [transport,((h.smul_left t).exp_left).eq,mul_assoc,exp_opposite,mul_one]

omit [CompleteSpace A] in
theorem transport_add (X : A) (t : ℝ) (P Q : A) :
    transport X t (P+Q) = transport X t P + transport X t Q := by
  simp only [transport,mul_add,add_mul]

omit [CompleteSpace A] in
theorem transport_sub (X : A) (t : ℝ) (P Q : A) :
    transport X t (P-Q) = transport X t P - transport X t Q := by
  simp only [transport,mul_sub,sub_mul]

omit [CompleteSpace A] in
theorem transport_smul (X : A) (t c : ℝ) (P : A) :
    transport X t (c • P) = c • transport X t P := by
  simp only [transport,mul_smul_comm,smul_mul_assoc]

theorem transport_mul (X : A) (t : ℝ) (P Q : A) :
    transport X t (P*Q) = transport X t P * transport X t Q := by
  have e : exp ((-t) • X) * exp (t • X) = 1 := by
    simpa only [neg_neg] using exp_opposite X (-t)
  unfold transport
  simp only [mul_assoc,← mul_assoc (exp ((-t) • X)),e,one_mul]

theorem transport_riccati {f X : A} (h : Commute f X) (P : A) (t : ℝ) :
    transport X t (riccati f P) = riccati f (transport X t P) := by
  simp only [riccati,transport_sub,transport_smul,transport_add,transport_mul,
    transport_fixed h.symm t]

theorem transport_defect {f X : A} (h : Commute f X) (P : A) (t : ℝ) :
    transport X t (defect f X P) =
      X*transport X t P - transport X t P*X - riccati f (transport X t P) := by
  simp only [defect,transport_sub,transport_mul,transport_fixed (Commute.refl X),
    transport_riccati h]

theorem transport_hasDerivAt (X P : A) (t : ℝ) :
    HasDerivAt (fun t => transport X t P)
      (X * transport X t P - transport X t P * X) t := by
  have hp := (hasDerivAt_exp_smul_const' X t).mul_const P
  have hm : HasDerivAt (fun t : ℝ => exp ((-t) • X)) (-(exp ((-t) • X)*X)) t := by
    simpa only [smul_neg,neg_smul,mul_neg] using (hasDerivAt_exp_smul_const (-X) t)
  convert hp.mul hm using 1
  · ext s; rfl
  · unfold transport
    noncomm_ring

theorem transport_hasDerivAt_riccati {f X : A} (h : Commute f X) (P : A) (t : ℝ) :
    HasDerivAt (fun t => transport X t P)
      (riccati f (transport X t P) + transport X t (defect f X P)) t := by
  rw [transport_defect h]
  convert transport_hasDerivAt X P t using 1
  abel

#print axioms transport_hasDerivAt_riccati

end Lattice.FlowConjugate
