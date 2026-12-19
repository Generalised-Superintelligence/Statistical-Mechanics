module

public import Continuum.WindowResponse
public import Continuum.AreaVariance

/-!
# From a two-point response to every positive Rényi index
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res affine line regular cont)
open Continuum.LogPotential (potential gradient)
open Continuum.PencilBound (Effect lower)
open Continuum.LogResolvent (ell)
open Continuum.Band (Window Dom kernel data)
open Continuum.FourierDuality (weight rows balance)
open Continuum.CutTrace (Profile)
open Continuum.SignedDuality (spec effect weightOf)
open Continuum.MixedWindow (Cuts mixed combined)
open Continuum.SpectralHessian (kernelPair)
open Continuum.VarianceResolvent (variance)
open Continuum.WindowHessian (overlap current)
open Continuum.SquareAverage (avg)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (model attenuation)
open Continuum.MixedReduction (Controls Conclusion)
open Continuum.ScaledMixed (scale)
open Continuum.UniformMixed (Gap)
namespace Continuum.ResponseTransfer

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

/-- A uniform error for the deformed cross term. The weights undo the
two endpoint factors in the Hessian of the logarithm. -/
def Flat (c r k m A : ℝ) : Prop :=
  ∀ z : ℝ, -1 < z → ∀ u ∈ unit, ∀ v ∈ unit,
    ‖c • (current X Y Z Γ z u v - attenuation z u v • overlap X Y Γ)‖ ≤
      A*r^(-k)*price z^m

variable {X Y Z Γ D} {c r k m A : ℝ}

theorem controls (a : Cuts D X Y Z) (p : 1 ≤ r) (b : 0 ≤ A)
    (g : Flat X Y Z Γ c r k m A) :
    Controls (mixed X Y Z Γ) (c * mixed X Y Z Γ variance) c r k (m+2) A := by
  right
  intro z h
  refine (WindowResponse.estimate a h (g z h)).trans ?_
  have t : 0 < 1+z := by linarith
  have q : 0 < price z := zero_lt_one.trans_le (LogResolvent.unit h)
  have u : |z| ≤ price z := by unfold price; exact
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  have j := pow_le_pow_left₀ (abs_nonneg _) u 2
  rw [sq_abs] at j
  have r₀ : 0 < r := zero_lt_one.trans_le p
  rw [Real.rpow_add q,Real.rpow_two,mul_comm (z^2),← mul_assoc (A*r^(-k))]
  exact mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ A*r^(-k)*price z^m)

theorem reduction (D Γ : Window E) {n : ℕ} {α δ : ℝ}
    (b : PatchCover.Local n (frontier Γ.region)) (d : 0 < δ) (p : 0 < α)
    (k₀ : 0 < k) (m₀ : 0 ≤ m) (A₀ : 0 ≤ A) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ {X Y Z : Window E} {r : ℝ}, Cuts D X Y Z → Gap X Y δ → 1 ≤ r →
        Flat X Y Z (scale Γ r) (r^n)⁻¹ r k m A →
        |(r^n)⁻¹ * mixed X Y Z (scale Γ r) (Renyi.entropy α) -
          (r^n)⁻¹ * mixed X Y Z (scale Γ r) variance * (Real.pi^2/6*(1+α⁻¹))| ≤ K*r^(-η) := by
  obtain ⟨F,f,l⟩ := AreaVariance.area D Γ b d
  obtain ⟨η,K,V,y,u,_,v⟩ := ScaledMixed.reduction D Γ b d p k₀
    (show 0 ≤ m+2 by linarith) A₀ f
  exact ⟨η,K,y,u,fun a g s e => (v a g (l a g s) s (controls a s A₀ e)).1⟩

end Continuum.ResponseTransfer
