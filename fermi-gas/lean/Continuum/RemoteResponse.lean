module

public import Continuum.IntervalArea

/-!
# A local trace under a change of the remote part of the potential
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
namespace Continuum.RemoteResponse

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D X Y Z Γ : Window E} {z u v r k A m δ N M : ℝ}

def readout (X Y Z Γ : Window E) (z u v : ℝ) :=
  weightOf X Γ (res (z • (u • kernel Γ X + (v • kernel Γ Y + kernel Γ Z))))

theorem distribute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C : H →L[ℂ] H) (z u v : ℝ) :
    u • (z • A) + (v • (z • B) + z • C) = z • (u • A + (v • B + C)) := by
  rw [smul_add z,smul_add z,smul_comm z u,smul_comm z v]

theorem change (a : Cuts D X Y Z) (Γ : Window E) (h : -1 < z) (b : u ∈ unit) :
    readout X Y Z Γ z u 0 - readout X Y Z Γ z u 1 =
      ∫ v in (0:ℝ)..1, z • current X Y Z Γ z u v := by
  have d : Effect (kernel Γ X+(kernel Γ Y+kernel Γ Z)) := by
    rw [← WindowHessian.combined_eq a Γ]
    exact effect _ _
  have p (v : ℝ) (j : v ∈ unit) :
      IsUnit (1 + (u • (z • kernel Γ X) + (v • (z • kernel Γ Y) + z • kernel Γ Z))) := by
    erw [distribute (kernel Γ X) (kernel Γ Y) (kernel Γ Z) z u v]
    exact PencilBound.invertible (PencilBound.triple (spec X Γ) (spec Y Γ) (spec Z Γ)
      (fun x => (d x).2) b j) h
  have t := MixedHessian.change (weightOf X Γ) p
  rw [← neg_sub,intervalIntegral.integral_neg,neg_inj] at t
  unfold readout
  rw [zero_smul ℝ (kernel Γ Y),zero_add,one_smul]
  simp only [smul_add z,smul_comm z u]
  refine t.trans ?_
  apply intervalIntegral.integral_congr
  intro v _
  simp only [MixedHessian.response,current,SpectralHessian.kernelPair,weightOf,
    mul_smul_comm,smul_mul_assoc]
  erw [distribute (kernel Γ X) (kernel Γ Y) (kernel Γ Z) z u v,ContinuousLinearMap.map_smul_of_tower]

theorem model (h : -1 < z) (u : ℝ) (w : ℂ) :
    (∫ v in (0:ℝ)..1, z • (attenuation z u v • w)) =
      (Real.log (1+z) / (1+u*z)) • w := by
  have j (v : ℝ) : z • (attenuation z u v • w) =
      SeparableResponse.weight z v • ((1+u*z)⁻¹ • w) := by
    rw [smul_smul,smul_smul]
    congr 1
    simp only [attenuation,SeparableResponse.weight,div_eq_mul_inv,mul_inv]
    ring
  simp_rw [j]
  rw [intervalIntegral.integral_smul_const,SeparableResponse.integral h,smul_smul,div_eq_mul_inv]

theorem section_continuous {F : ℝ → ℝ → ℂ}
    (t : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (unit ×ˢ unit)) (b : u ∈ unit) :
    ContinuousOn (F u) unit := by
  have m : ContinuousOn (fun v : ℝ => (u,v)) unit := by fun_prop
  exact t.comp m (show MapsTo (fun v : ℝ => (u,v)) unit (unit ×ˢ unit) from fun _ j => ⟨b,j⟩)

theorem estimate (a : Cuts D X Y Z) (h : -1 < z) (b : u ∈ unit)
    (d : ∀ v ∈ unit, ‖current X Y Z Γ z u v - attenuation z u v • overlap X Y Γ‖ ≤ A) :
    ‖readout X Y Z Γ z u 0 - readout X Y Z Γ z u 1 -
      (Real.log (1+z) / (1+u*z)) • overlap X Y Γ‖ ≤ |z| * A := by
  have c := section_continuous (F:=current X Y Z Γ z) (WindowResponse.regular a Γ h) b
  have f : ContinuousOn (fun v => attenuation z u v) unit :=
    (show Continuous (fun v : ℝ => (1+u*z)*(1+v*z)) by fun_prop).continuousOn.inv₀
      fun _ j => (mul_pos (SeparableResponse.positive h b) (SeparableResponse.positive h j)).ne'
  have g : ContinuousOn (fun _ : ℝ => z) unit := continuousOn_const
  have i : ContinuousOn (fun _ : ℝ => overlap X Y Γ) unit := continuousOn_const
  rw [change a Γ h b,← model h u (overlap X Y Γ),
    ← intervalIntegral.integral_sub (f := fun v => z • current X Y Z Γ z u v)
      (g := fun v => z • (attenuation z u v • overlap X Y Γ)) (SquareFTC.integrate (g.smul c)) (SquareFTC.integrate (g.smul (f.smul i)))]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |z| * A) ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one]
  intro v j
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (d v (Ioc_subset_Icc_self j)) (abs_nonneg _)

end Continuum.RemoteResponse
