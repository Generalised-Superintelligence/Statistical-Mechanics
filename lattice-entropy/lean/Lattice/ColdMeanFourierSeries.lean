module

public import Lattice.Symbol
public import Lattice.ColdWalk

/-! Absolute Fourier summability gives an almost-everywhere Fourier expansion. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology UnitAddTorus
open scoped Classical BigOperators
open Lattice.Symbol
namespace Lattice.ColdMean

variable {d : Type*} [Fintype d] {a b : UnitAddTorus d → ℝ}

theorem fourier_norm_point (h : d → ℤ) (x : UnitAddTorus d) : ‖mFourier h x‖ ≤ 1 := by
  exact ((mFourier h).norm_coe_le_norm x).trans_eq mFourier_norm

omit [Fintype d] in
theorem occupation_norm (ha : Occupation a) (x : UnitAddTorus d) : ‖(a x:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.bounds x).1]
  exact (ha.bounds x).2

theorem fourier_series_ae (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖)) :
    ∀ᵐ x : UnitAddTorus d, HasSum (fun h => coeff a h * mFourier h x) (a x : ℂ) := by
  let v := ha.lp.toLp (fun t => (a t:ℂ))
  have ve : (⇑v) =ᵐ[volume] (fun t => (a t:ℂ)) := ha.lp.coeFn_toLp
  have vc : mFourierCoeff (⇑v) = coeff a := by
    funext h
    apply integral_congr_ae
    filter_upwards [ve] with t ht
    rw [ht]
  let f : (d → ℤ) → C(UnitAddTorus d,ℂ) := fun h => coeff a h • mFourier h
  have hs : Summable f := by
    apply Summable.of_norm
    simpa only [f,norm_smul,mFourier_norm,mul_one] using hc
  let F := ∑' h, f h
  have hF : HasSum f F := hs.hasSum
  have L : (ContinuousMap.toLp 2 volume ℂ) F = v := by
    have h1 := (ContinuousMap.toLp 2 volume ℂ).hasSum hF
    have h2 := hasSum_mFourier_series_L2 v
    rw [vc] at h2
    simp only [f,map_smul] at h1
    exact h1.unique h2
  have aeF : (⇑F) =ᵐ[volume] (fun t => (a t:ℂ)) := by
    have he := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume F
    rw [L] at he
    exact he.symm.trans ve
  filter_upwards [aeF] with x hx
  have ht := (ContinuousMap.evalCLM ℂ x).hasSum hF
  simpa only [f,map_smul,ContinuousMap.evalCLM_apply,smul_eq_mul,hx] using ht

#print axioms fourier_series_ae

end Lattice.ColdMean
