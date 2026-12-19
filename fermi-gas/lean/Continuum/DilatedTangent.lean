module

public import Continuum.PatchFlatness

/-!
# Tangent orientation in the Fourier normalization
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric InnerProductSpace
open scoped Classical ENNReal InnerProductSpace
open Continuum.TangentTiles (Accurate)
open Continuum.BallPartition (Local)
open Continuum.SlabSize (slab)
open scoped Pointwise
open Continuum.Band (Window)
open Continuum.WholeSpace (angular)
open Continuum.AngularBand (occupied)
open Continuum.ScaledMixed (scale)
open Continuum.PatchFlatness (Quadratic)
namespace Continuum.DilatedTangent

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


variable {U : Set E} {Γ : Window E} {C t ρ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reverse (h : Quadratic U C) (w : 0 < t) :
    Quadratic ((fun x : E => (-t) • x) ⁻¹' U) (C*t) := by
  intro y a
  have k : (-t) • y ∈ frontier U := by
    change y ∈ (Homeomorph.smulOfNeZero (-t) (neg_ne_zero.mpr w.ne') : E ≃ₜ E) ⁻¹' frontier U
    rw [Homeomorph.preimage_frontier]
    exact a
  obtain ⟨ν,p,b⟩ := h _ k
  refine ⟨-ν,by rw [norm_neg,p],fun x d => ?_⟩
  have u : ⟪ν,(-t) • x - (-t) • y⟫_ℝ = t * ⟪-ν,x-y⟫_ℝ := by
    rw [← smul_sub,real_inner_smul_right,inner_neg_left,neg_mul,mul_neg]
  have sign (z : ℝ) : t*z ≤ 0 ↔ z ≤ 0 := by
    simpa only [mul_zero] using (show t*z ≤ t*0 ↔ z ≤ 0 from mul_le_mul_iff_right₀ w)
  rw [mem_preimage,b,u,sign]
  rw [u,abs_mul,abs_of_pos w,← smul_sub,norm_smul,norm_neg,Real.norm_of_nonneg w.le]
  convert mul_lt_mul_of_pos_left d w using 1
  ring

theorem occupation (Γ : Window E) (a : 0 < ρ) :
    occupied (scale Γ ρ) = (fun x => (-(ρ⁻¹ * (2*Real.pi))) • x) ⁻¹' Γ.region := by
  ext x
  change angular x ∈ ρ • Γ.region ↔ _
  rw [mem_smul_set_iff_inv_smul_mem₀ a.ne',angular,smul_smul,mul_neg]
  rfl

theorem scaled (h : Quadratic Γ.region C) (a : 0 < ρ) :
    Quadratic (occupied (scale Γ ρ)) ((C*(2*Real.pi))*ρ⁻¹) := by
  rw [occupation Γ a,show C*(2*Real.pi)*ρ⁻¹ = C*(ρ⁻¹ * (2*Real.pi)) by ring]
  exact reverse h (by positivity)

end Continuum.DilatedTangent
