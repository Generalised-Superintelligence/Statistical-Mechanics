module

public import Continuum.DressedProjection

/-!
# Triangular factorization of the deformed projection
-/

@[expose] public section
noncomputable section
open ContinuousLinearMap
open Continuum.DressedProjection (Solves left right)
namespace Continuum.FactorIdentity

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P T V A B : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem equation (l : P*A*P = A*P) (r : P*B*P = P*B) (e : (1+V)*A = B)
    (d : B*T = 1) : P * right (A*P*T) V = A*P*T := by
  rw [right,mul_sub,mul_one,sub_eq_iff_eq_add,← mul_assoc P,← mul_assoc (P*V),
    ← mul_assoc (P*V),← add_mul]
  have a : A*P+P*V*A*P = P*B := by
    calc
      _ = P*A*P+P*V*A*P := by rw [l]
      _ = P*B*P := by
        rw [← e,add_mul,one_mul,mul_add,add_mul,← mul_assoc P V]
      _ = P*B := r
  rw [a,mul_assoc,d,mul_one]

theorem solves (p : adjoint P = P) (m : adjoint V = V)
    (l : P*A*P = A*P) (r : P*B*P = P*B) (e : (1+V)*A = B)
    (d : B*adjoint A = 1) : Solves P (A*P*adjoint A) V := by
  have h := equation l r e d
  refine ⟨?_, h⟩
  unfold right at h
  have a := congrArg star h
  have p' : star P = P := p
  have m' : star V = V := m
  have s : star (adjoint A) = A := adjoint_adjoint _
  have t : star A = adjoint A := rfl
  simpa only [left,star_sub,star_mul,star_one,s,t,p',m',mul_assoc] using a

omit [CompleteSpace H] in
theorem compare {Q R : H →L[ℂ] H} (h : Solves P Q V) (k : Solves T R V) :
    Q-R = left Q V * (P-T) * right R V := by
  rw [mul_sub,sub_mul,h.first,mul_assoc _ T,k.second]
  rw [left,right,mul_sub,sub_mul,mul_one,one_mul,mul_assoc]
  abel

end Continuum.FactorIdentity
