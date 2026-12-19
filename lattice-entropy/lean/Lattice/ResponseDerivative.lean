module

public import Lattice.LayerResponse
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Differentiation of the layer Schur complement

All derivatives here are in operator norm over the complex field.
The inverse is differentiated at an invertible diagonal block. This
also identifies the derivative of a locally exact compressed exponential.
-/

@[expose] public section
noncomputable section
open Filter Topology ContinuousLinearMap
open Lattice.LayerFactor (Operator)
open Lattice.LayerSchur (diagonal Schur)
open Lattice.LayerResponse (middle tangent)
namespace Lattice.ResponseDerivative

variable {G : Type*}
variable {A : ℂ → Operator G} {D : Operator G} {z : ℂ}

theorem inverse_derivative (h : HasDerivAt A D z) (u : IsUnit (A z)) :
    HasDerivAt (fun w => Ring.inverse (A w))
      (-(Ring.inverse (A z) * D * Ring.inverse (A z))) z := by
  have p := hasFDerivAt_ringInverse (𝕜 := ℂ) u.unit
  rw [u.unit_spec] at p
  have q := p.comp_hasDerivAt z h
  simpa only [Function.comp_def,neg_apply,mulLeftRight_apply,
    ← Ring.inverse_unit,u.unit_spec] using q

theorem diagonal_derivative (P : Operator G) (h : HasDerivAt A D z) :
    HasDerivAt (fun w => diagonal P (A w)) (P*D*P) z :=
  HasDerivAt.const_add (1-P) ((HasDerivAt.const_mul P h).mul_const P)

theorem middle_derivative (P : Operator G) (h : HasDerivAt A D z)
    (u : IsUnit (diagonal P (A z))) :
    HasDerivAt (fun w => middle P (A w))
      (-(middle P (A z)*D*middle P (A z))) z := by
  have p := inverse_derivative (diagonal_derivative P h) u
  convert (HasDerivAt.const_mul P p).mul_const P using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro x
    simp only [middle,mul_apply_eq_comp,neg_apply,map_neg]

theorem schur_derivative (P : Operator G) (h : HasDerivAt A D z)
    (u : IsUnit (diagonal P (A z))) :
    HasDerivAt (fun w => Schur P (A w)) (tangent P (A z) D) z := by
  have p := middle_derivative P h u
  have q := h.sub ((h.mul p).mul h)
  convert q using 1
  · funext w
    exact LayerResponse.formula P (A w)
  · apply ContinuousLinearMap.ext
    intro x
    simp only [tangent,Pi.mul_apply,mul_apply_eq_comp,sub_apply,add_apply,neg_apply,
      map_neg]
    abel

/-- A locally exact identity for the compressed Schur complement gives
the corresponding exact derivative identity on the tangent layer. -/
theorem compressed_exponential (P Q T : Operator G) (z : ℂ)
    (u : IsUnit (diagonal P (1+(Complex.exp z-1) • T)))
    (e : ∀ᶠ w in 𝓝 z,
      Q * Schur P (1+(Complex.exp w-1) • T) * Q =
        Q * NormedSpace.exp (w • (Q*T*Q)) * Q) :
    Q * tangent P (1+(Complex.exp z-1) • T) (Complex.exp z • T) * Q =
      Q * ((Q*T*Q) * NormedSpace.exp (z • (Q*T*Q))) * Q := by
  have a : HasDerivAt (fun w : ℂ => 1+(Complex.exp w-1) • T) (Complex.exp z • T) z :=
    HasDerivAt.const_add 1 (((Complex.hasDerivAt_exp z).sub_const 1).smul_const T)
  have p := (HasDerivAt.const_mul Q (schur_derivative P a u)).mul_const Q
  have q := (HasDerivAt.const_mul Q (hasDerivAt_exp_smul_const' (Q*T*Q) z)).mul_const Q
  exact p.unique (q.congr_of_eventuallyEq e)

#print axioms schur_derivative
#print axioms compressed_exponential

end Lattice.ResponseDerivative
