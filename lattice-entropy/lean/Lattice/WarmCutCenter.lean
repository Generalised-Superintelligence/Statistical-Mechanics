module

public import Lattice.WarmCut

/-!
# The centered occupation operator

Under the lattice Fourier isometry the centered operator is multiplication
by the real scalar symbol 2a−1. Its strict norm bound is therefore the
uniform scalar gap from the endpoints.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory UnitAddTorus ContinuousLinearMap
open scoped Classical
namespace Lattice.WarmCut

open Lattice.LatticeFourier
open Lattice.Symbol (Occupation)

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def center (ha : Occupation a) : Operator (d → ℤ) := (2:ℝ) • op ha - 1

def torusCenter (ha : Occupation a) : Torus d →L[ℂ] Torus d := (2:ℂ) • multiplier ha - 1

theorem torusCenter_acts (ha : Occupation a) :
    Continuum.Multipliers.Acts (torusCenter ha) (fun t => (↑(2*a t-1):ℂ)) := by
  apply Continuum.Multipliers.congr (Continuum.Multipliers.sub
    (Continuum.Multipliers.scale (multiplier_acts ha) 2) Continuum.Multipliers.one)
  exact ae_of_all _ fun t => by simp [smul_eq_mul]

theorem center_intertwine (ha : Occupation a) (x : LatticeFourier.Space d) :
    toTorus d (center ha x) = torusCenter ha (toTorus d x) := by
  change toTorus d ((2:ℝ) • op ha x-x) = (2:ℂ) • multiplier ha (toTorus d x)-toTorus d x
  rw [map_sub,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,intertwine]
  norm_num

theorem center_bound (ha : Occupation a) {ρ : ℝ} (hρ : 0≤ρ) (h : ∀ t, |2*a t-1|≤ρ) : ‖center ha‖≤ρ := by
  have hb : ‖torusCenter ha‖≤ρ := Continuum.Multipliers.bound (torusCenter_acts ha) hρ
    (ae_of_all _ fun t => by rw [Complex.norm_real,Real.norm_eq_abs]; exact h t)
  apply opNorm_le_bound _ hρ
  intro x
  rw [← (toTorus d).norm_map (center ha x),center_intertwine]
  exact ((torusCenter ha).le_of_opNorm_le hb _).trans_eq (by rw [(toTorus d).norm_map])

theorem center_selfAdjoint (ha : Occupation a) : IsSelfAdjoint (center ha) := by
  change adjoint ((2:ℝ) • op ha - 1) = (2:ℝ) • op ha - 1
  rw [map_sub]
  have h : adjoint ((2:ℝ) • op ha) = (2:ℝ) • op ha := by
    have hs := RCLike.real_smul_eq_coe_smul (K := ℂ) (2:ℝ) (op ha)
    rw [hs,map_smulₛₗ,LatticeFourier.selfAdjoint,RCLike.ofReal_eq_complex_ofReal,Complex.conj_ofReal]
  rw [h,ContinuousLinearMap.adjoint_one]

theorem center_contract (ha : Occupation a) : ‖center ha‖≤1 := by
  refine center_bound ha zero_le_one fun t => abs_le.mpr ?_
  constructor <;> linarith [(ha.bounds t).1,(ha.bounds t).2]

end Lattice.WarmCut
