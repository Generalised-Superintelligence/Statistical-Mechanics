module

public import Continuum.TraceDefect

/-!
# The resolvent identity localized by an auxiliary multiplier
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.TraceForm (Has)
open Continuum.TraceDefect (Diagonal Cross defect)
namespace Continuum.DressedProjection

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {P Q L R V X Y χ : H →L[ℂ] H}
variable {τ : (H →L[ℂ] H) → ℂ} {s t : ℂ}

def left (Q V : H →L[ℂ] H) := 1-Q*V
def right (Q V : H →L[ℂ] H) := 1-V*Q

structure Solves (P Q V : H →L[ℂ] H) : Prop where
  first : left Q V * P = Q
  second : P * right Q V = Q

structure Separates (χ X Y : H →L[ℂ] H) : Prop where
  onLeft : χ*X = X
  onRight : X*χ = X
  offLeft : χ*Y = 0
  offRight : Y*χ = 0

omit [CompleteSpace H]

theorem identity (h : Solves P Q V) (c : χ*V = V*χ) :
    Q*χ - χ*Q = left Q V * (P*χ-χ*P) * right Q V := by
  rw [mul_sub,sub_mul,← mul_assoc _ P,h.first,
    mul_assoc (left Q V) (χ*P),mul_assoc χ,h.second]
  rw [right,left,mul_sub,sub_mul,mul_one,one_mul,
    mul_assoc Q χ,← mul_assoc χ V,c,mul_assoc Q V,mul_assoc V χ]
  abel

theorem reverse (a : Separates χ X Y) (Q : H →L[ℂ] H) :
    Cross Y Q X = Y * (Q*χ-χ*Q) * X := by
  rw [mul_sub,sub_mul,← mul_assoc Y χ,a.offRight,zero_mul,zero_mul,sub_zero,
    mul_assoc,mul_assoc,a.onLeft]
  rfl

theorem forward (a : Separates χ X Y) (P : H →L[ℂ] H) :
    Cross X P Y = -(X * (P*χ-χ*P) * Y) := by
  rw [mul_sub,sub_mul,← mul_assoc X χ,a.onRight,mul_assoc X (P*χ),mul_assoc P χ,
    a.offLeft,mul_zero,mul_zero,zero_sub,neg_neg]
  rfl

theorem deformed (h : Solves P Q V) (c : χ*V = V*χ) (a : Separates χ X Y)
    (p : Diagonal P τ) (T : H →L[ℂ] H) :
    Has (T * Cross Y Q X) (defect τ χ (right Q V * X * T * Y * left Q V)) := by
  have g : Has _ _ := TraceDefect.commute p χ
    (T*Y*left Q V) (right Q V*X)
  rw [reverse a,identity h c]
  simp only [mul_assoc] at g ⊢
  exact @g

theorem undressed (a : Separates χ X Y) (p : Diagonal P τ) (T : H →L[ℂ] H) :
    Has (Cross X P Y * T) (-defect τ χ (Y*T*X)) := by
  have g : Has _ _ := TraceDefect.commute p χ X (Y*T)
  have e : Has _ _ := TraceForm.smul g (-1)
  rw [forward a]
  simp only [neg_one_smul,one_mul,neg_mul,mul_assoc] at e ⊢
  exact @e

end Continuum.DressedProjection
