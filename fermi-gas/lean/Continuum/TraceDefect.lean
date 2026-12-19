module

public import Continuum.TraceCycle

/-!
# Moving a single commutator through a trace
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
namespace Continuum.TraceDefect

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {P Q L R V X Y χ : H →L[ℂ] H}
variable {τ : (H →L[ℂ] H) → ℂ} {s t : ℂ}

def Diagonal (P : H →L[ℂ] H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  ∀ L R : H →L[ℂ] H, Has (L*P*R) (τ (R*L))

def defect (τ : (H →L[ℂ] H) → ℂ) (χ T : H →L[ℂ] H) :=
  τ (χ*T) - τ (T*χ)

def Cross (X P Y : H →L[ℂ] H) := X * P * Y

omit [CompleteSpace H]

theorem commute (h : Diagonal P τ) (χ L R : H →L[ℂ] H) :
    Has (L * (P*χ-χ*P) * R) (defect τ χ (R*L)) := by
  have x : Has (L*P*(χ*R)) (τ (χ*R*L)) := h L (χ*R)
  have y : Has (L*χ*P*R) (τ (R*(L*χ))) := h (L*χ) R
  have z : Has (L*P*(χ*R) - L*χ*P*R) (τ (χ*R*L)-τ (R*(L*χ))) := TraceForm.sub x y
  simp only [mul_assoc] at z
  simp only [defect,mul_sub,sub_mul,mul_assoc]
  exact @z

theorem cyclic (h : Diagonal P τ) (L R U V : H →L[ℂ] H) :
    Has (U * (L*P*R) * V) (τ (R*V*U*L)) := by
  have z : Has ((U*L)*P*(R*V)) (τ (R*V*(U*L))) := h (U*L) (R*V)
  simp only [mul_assoc] at z ⊢
  exact @z

theorem swap (h : Diagonal P τ) (X Y U V T : H →L[ℂ] H) :
    ∃ r : ℂ, Has (U * Cross X P Y * V * T) r ∧ Has (Cross X P Y * (V*T*U)) r := by
  refine ⟨τ (Y*V*T*U*X),?_,?_⟩
  · have z : Has ((U*X)*P*(Y*V*T)) (τ (Y*V*T*(U*X))) := h _ _
    simp only [Cross,mul_assoc] at z ⊢
    exact @z
  have z : Has (X*P*(Y*V*T*U)) (τ (Y*V*T*U*X)) := h _ _
  simp only [Cross,mul_assoc] at z ⊢
  exact @z

end Continuum.TraceDefect
