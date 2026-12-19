module

public import Continuum.WindowVariance
public import Continuum.SeparableResponse

/-!
# A pointwise response criterion for the logarithmic interaction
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
namespace Continuum.WindowResponse

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (D X Y Z Γ : Window E)

variable {D X Y Z Γ} {c z e : ℝ}

theorem regular (a : Cuts D X Y Z) (Γ : Window E) (h : -1 < z) :
    ContinuousOn (fun p : ℝ × ℝ => current X Y Z Γ z p.1 p.2) (unit ×ˢ unit) := by
  let P := fun p : ℝ × ℝ => z • (p.1 • kernel Γ X + (p.2 • kernel Γ Y + kernel Γ Z))
  have d : Effect (kernel Γ X+(kernel Γ Y+kernel Γ Z)) := by
    rw [← WindowHessian.combined_eq a Γ]
    exact effect _ _
  have w : ContinuousOn (fun p => res (P p)) (unit ×ˢ unit) := by
    refine ResolventPath.regular (p := P) (by unfold P; fun_prop) ?_
    intro p hp
    exact PencilBound.invertible (PencilBound.triple (spec X Γ) (spec Y Γ) (spec Z Γ)
      (fun x => (d x).2) hp.1 hp.2) h
  exact (weightOf X Γ).continuous.comp_continuousOn ((w.mul continuousOn_const).mul w)

theorem average (a : Cuts D X Y Z) (Γ : Window E) (c : ℝ) (h : -1 < z) :
    avg (fun p => c • ((z^2:ℝ) • current X Y Z Γ z p.1 p.2)) =
      -Complex.ofReal (c * mixed X Y Z Γ (ell z)) := by
  rw [Complex.ofReal_mul,WindowHessian.identity a Γ h,mul_neg,neg_neg]
  simp only [avg,← Complex.coe_smul,smul_eq_mul,
    intervalIntegral.integral_const_mul]

theorem reference (a : Cuts D X Y Z) (Γ : Window E) (c : ℝ) (h : -1 < z) :
    avg (fun p => c • model z p.1 p.2 (overlap X Y Γ)) =
      -Complex.ofReal (c * mixed X Y Z Γ variance * ((Real.log (1+z))^2/2)) := by
  have d := SeparableResponse.average h (overlap X Y Γ)
  unfold avg at d ⊢
  simp only [intervalIntegral.integral_smul,d]
  rw [Complex.ofReal_mul,Complex.ofReal_mul,WindowVariance.identity a Γ,Complex.ofReal_div,
    Complex.ofReal_ofNat,← Complex.coe_smul,smul_eq_mul,← Complex.coe_smul,smul_eq_mul]
  ring

theorem estimate (a : Cuts D X Y Z) (h : -1 < z)
    (w : ∀ u ∈ unit, ∀ v ∈ unit,
      ‖c • (current X Y Z Γ z u v - attenuation z u v • overlap X Y Γ)‖ ≤ e) :
    |c * mixed X Y Z Γ (ell z) - c * mixed X Y Z Γ variance * ((Real.log (1+z))^2/2)| ≤
      z^2 * e := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← norm_neg,neg_sub',
    ← average a Γ c h,← reference a Γ c h]
  refine SquareAverage.error ((continuousOn_const (c := c)).smul
    ((continuousOn_const (c := z^2)).smul (regular a Γ h))) ((continuousOn_const (c := c)).smul
      (SeparableResponse.regular h (overlap X Y Γ))) ?_
  intro u hu v hv
  dsimp only
  rw [SeparableResponse.product,← smul_sub,← smul_sub,smul_comm c (z^2),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (w u hu v hv) (sq_nonneg _)

end Continuum.WindowResponse
