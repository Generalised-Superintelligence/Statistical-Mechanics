module

public import Lattice.FlowConjugateCore
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! The linear inhomogeneous residual equation for the conjugated flow. -/

@[expose] public section
noncomputable section
open NormedSpace
namespace Lattice.FlowConjugate

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def factor (f P : A) (t : ℝ) : A :=
  exp ((-t/2) • f) * (1+(exp (t • f)-1)*P)

def source (f P : A) (t : ℝ) : A :=
  exp ((t/2) • f)*P

def residual (f X P : A) (t : ℝ) : A :=
  transport X t P * factor f P t - source f P t

omit [CompleteSpace A] in
theorem residual_zero (f X P : A) : residual f X P 0 = 0 := by
  simp [residual,factor,source,transport_zero,exp_zero]

theorem exp_half_product (f : A) (t : ℝ) :
    exp ((-t/2) • f) * exp (t • f) = exp ((t/2) • f) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [← exp_add_of_commute (((Commute.refl f).smul_left (-t/2)).smul_right t),
    ← add_smul,show (-t/2)+t = t/2 by ring]

theorem exp_half_hasDerivAt (f : A) (t : ℝ) :
    HasDerivAt (fun t : ℝ => exp ((t/2) • f))
      ((1/2:ℝ) • (f*exp ((t/2) • f))) t := by
  have h := hasDerivAt_exp_smul_const' ((1/2:ℝ) • f) t
  have e (s : ℝ) : s • ((1/2:ℝ) • f) = (s/2) • f := by
    rw [smul_smul,show s*(1/2) = s/2 by ring]
  simpa only [e,smul_mul_assoc] using h

theorem exp_neg_half_hasDerivAt (f : A) (t : ℝ) :
    HasDerivAt (fun t : ℝ => exp ((-t/2) • f))
      (-(1/2:ℝ) • (f*exp ((-t/2) • f))) t := by
  have h := hasDerivAt_exp_smul_const' (-(1/2:ℝ) • f) t
  have e (s : ℝ) : s • (-(1/2:ℝ) • f) = (-s/2) • f := by
    rw [smul_smul,show s*(-(1/2)) = -s/2 by ring]
  simpa only [e,smul_mul_assoc] using h

theorem source_hasDerivAt (f P : A) (t : ℝ) :
    HasDerivAt (source f P) ((1/2:ℝ) • (f*source f P t)) t := by
  change HasDerivAt (fun t : ℝ => exp ((t/2) • f)*P) _ t
  simpa only [source,smul_mul_assoc,mul_assoc] using (exp_half_hasDerivAt f t).mul_const P

theorem factor_hasDerivAt (f P : A) (t : ℝ) :
    HasDerivAt (factor f P) (-(1/2:ℝ) • (f*factor f P t) + f*source f P t) t := by
  have hp := HasDerivAt.const_add 1
    (((hasDerivAt_exp_smul_const' f t).sub_const 1).mul_const P)
  have hm := exp_neg_half_hasDerivAt f t
  have hW := hm.mul hp
  change HasDerivAt (factor f P) _ t at hW
  convert hW using 1
  · unfold factor source
    rw [smul_mul_assoc,mul_assoc f]
    congr 1
    simp only [← mul_assoc]
    rw [(((Commute.refl f).smul_right (-t/2)).exp_right).eq.symm,
      mul_assoc f (exp ((-t/2) • f)) (exp (t • f)),exp_half_product, mul_assoc]

theorem residual_hasDerivAt {f X : A} (h : Commute f X) (P : A) (t : ℝ) :
    HasDerivAt (residual f X P)
      (((1/2:ℝ) • f - transport X t P*f)*residual f X P t +
        transport X t (defect f X P)*factor f P t) t := by
  have hb := transport_hasDerivAt_riccati h P t
  have hf := factor_hasDerivAt f P t
  have hg := source_hasDerivAt f P t
  have hR := (hb.mul hf).sub hg
  change HasDerivAt (residual f X P) _ t at hR
  convert hR using 1
  unfold residual riccati
  simp only [sub_mul,mul_sub,mul_add,add_mul,smul_add,smul_mul_assoc,neg_smul,mul_assoc,mul_neg]
  rw [mul_smul_comm]
  abel

#print axioms residual_zero
#print axioms residual_hasDerivAt

end Lattice.FlowConjugate
