module

public import Continuum.IntervalShells

/-!
# Dilation of the localized band resolvent
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Classical
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res)
open Continuum.PencilBound (Effect)
open Continuum.Band (Window Dom kernel data)
open Continuum.SignedDuality (spec effect weightOf)
open Continuum.MixedWindow (Cuts combined)
open Continuum.WindowHessian (overlap current)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (attenuation)
open Continuum.ScaledMixed (scale)
open Continuum.UniformMixed (Gap)
open Continuum.WindowVariation (Variation)
open ContinuousLinearMap
open Continuum.VolumeTransport (pull Valid)
open Continuum.IntervalShells (segment)
open Continuum.RoundWindow (reference)
namespace Continuum.IntervalTransport

universe u
variable {H G : Type u} [NormedAddCommGroup H] [NormedAddCommGroup G]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ G] [CompleteSpace H]

theorem transport (e : H ≃ₗᵢ[ℂ] G) {P A : H →L[ℂ] H} {Q B : G →L[ℂ] G}
    {F : (H →L[ℂ] H) →L[ℂ] ℂ} {J : (G →L[ℂ] G) →L[ℂ] ℂ}
    (hp : TraceWeight.Represents P F) (hq : TraceWeight.Represents Q J)
    (a : ∀ x, e (P x) = Q (e x)) (b : ∀ x, e (A x) = B (e x))
    (u : IsUnit (1 + A)) (v : IsUnit (1 + B)) :
    F (res A) = J (res B) := by
  have r (x : H) : e (res A x) = res B (e x) := by
    have l := DFunLike.congr_fun (Ring.mul_inverse_cancel (1+A) u) x
    change res A x + A (res A x) = x at l
    have k := DFunLike.congr_fun (Ring.inverse_mul_cancel (1+B) v) (e (res A x))
    change res B (e (res A x) + B (e (res A x))) = e (res A x) at k
    rw [← b,← map_add,l] at k
    exact k.symm
  obtain ⟨I,c,_⟩ := exists_hilbertBasis ℂ H
  let d : HilbertBasis I ℂ G := HilbertBasis.ofRepr (e.symm.trans c.repr)
  have m (i : I) : d i = e (c i) := rfl
  refine (TraceForm.right hp (res A) c).unique
    ((TraceForm.right hq (res B) d).congr_fun fun i => ?_)
  change ⟪c i,P (res A (c i))⟫_ℂ = ⟪d i,Q (res B (d i))⟫_ℂ
  rw [m,← r,← a,e.inner_map_map]

variable {D X Γ : Window ℝ} {r z : ℝ}

def dilate (Γ : Window ℝ) (p : r ≠ 0) : Dom (scale Γ r) ≃ₗᵢ[ℂ] Dom Γ :=
  let h := ScalarChange.valid Γ p
  let g : Dom (scale Γ r) →ₗᵢ[ℂ] Dom Γ := ⟨VolumeTransport.linear h,VolumeTransport.norm_eq h⟩
  LinearIsometryEquiv.ofSurjective g (fun f => ⟨pull (VolumeTransport.inverse h) f,
    VolumeTransport.onto h f⟩)

theorem intertwine (p : r ≠ 0) (Γ D : Window ℝ) (x : Dom (scale Γ r)) :
    dilate Γ p (kernel (scale Γ r) D x) = kernel Γ (scale D r) (dilate Γ p x) := by
  let h := ScalarChange.valid Γ p
  have a := DualChange.conjugate h (ScalarChange.valid D p)
    (by intro x y; change ⟪r • x,y⟫_ℝ = ⟪x,r • y⟫_ℝ
        rw [real_inner_smul_left,real_inner_smul_right])
  rw [OrthogonalJoin.embed,adjoint_adjoint] at a
  apply ext_inner_left ℂ
  intro y
  obtain ⟨f,rfl⟩ := (dilate Γ p).surjective y
  rw [LinearIsometryEquiv.inner_map_map,← a,comp_apply,comp_apply,adjoint_inner_right]
  rfl

def sample (D X Γ : Window ℝ) (z : ℝ) := weightOf X Γ (res (z • kernel Γ D))

theorem scaling (h : -1 < z) (p : r ≠ 0) (D X Γ : Window ℝ) :
    sample D X (scale Γ r) z = sample (scale D r) (scale X r) Γ z := by
  refine transport (dilate Γ p) (SignedDuality.represents X _) (SignedDuality.represents _ Γ)
    (intertwine p Γ X) ?_ (PencilBound.invertible (effect D _) h)
    (PencilBound.invertible (effect _ _) h)
  intro x
  rw [smul_apply,smul_apply,← intertwine]
  exact map_smul_of_tower (VolumeTransport.pull (ScalarChange.valid Γ p)) z _

open Continuum.RemoteInterval (referenceShift residual change)
open Continuum.RemoteResponse (readout)

theorem ext {X Y : Window ℝ} (e : X.region = Y.region) : X = Y := by
  cases X
  cases Y
  congr

theorem scale_segment (p : 0 < r) (a b : ℝ) :
    scale (segment a b) r = segment (r*a) (r*b) := by
  apply ext
  ext x
  change (∃ y ∈ Ico a b, r*y = x) ↔ x ∈ Ico (r*a) (r*b)
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left h.1 p.le,mul_lt_mul_of_pos_left h.2 p⟩
  · intro h
    refine ⟨x/r,⟨(le_div_iff₀ p).mpr ?_,(div_lt_iff₀ p).mpr ?_⟩,mul_div_cancel₀ _ p.ne'⟩
    · rw [mul_comm]; exact h.1
    · rw [mul_comm]; exact h.2

def corrected (D X Γ : Window ℝ) (z u : ℝ) :=
  (1+u*z) • sample D X Γ z -
    Real.log (1+z) • ((1+u*referenceShift) • sample D X Γ referenceShift)

theorem rescale (h : -1 < z) (p : r ≠ 0) (D X Γ : Window ℝ) (u : ℝ) :
    corrected D X (scale Γ r) z u = corrected (scale D r) (scale X r) Γ z u := by
  have e : -1 < referenceShift := by unfold referenceShift; linarith [Real.exp_pos 1]
  rw [corrected,corrected,scaling h p,scaling e p]

variable {Y Z W : Window ℝ}

theorem interior (a : Cuts W X Y Z) (Γ : Window ℝ) (z : ℝ) :
    residual X Y Z Γ z 1 =
      corrected (Band.union X Z) X Γ z 1 - corrected (combined X Y Z) X Γ z 1 := by
  simp only [RemoteInterval.residual,RemoteInterval.change,readout,corrected,sample,WindowHessian.combined_eq a,
    SignedDuality.union X Z Γ a.xz,one_smul,show ∀ T : Dom Γ →L[ℂ] Dom Γ, (0:ℝ) • T = 0
      from fun T => zero_smul ℝ T,zero_add,smul_sub]
  abel

theorem exterior (a : Cuts W X Y Z) (Γ : Window ℝ) (z : ℝ) :
    residual X Y Z Γ z 0 =
      corrected Z X Γ z 0 - corrected (Band.union Y Z) X Γ z 0 := by
  simp only [RemoteInterval.residual,RemoteInterval.change,readout,corrected,sample,
    SignedDuality.union Y Z Γ a.yz,one_smul,show ∀ T : Dom Γ →L[ℂ] Dom Γ, (0:ℝ) • T = 0
      from fun T => zero_smul ℝ T,zero_add,smul_sub]
  abel

end Continuum.IntervalTransport
