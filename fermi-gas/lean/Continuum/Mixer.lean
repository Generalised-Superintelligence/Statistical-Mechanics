module

public import Continuum.Copies

/-!
# A scalar phase acting on the antisymmetric copy
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
open Continuum.SpectrumCount (Light)
open Continuum.OrthogonalJoin (embed)
open WithLp
open Continuum.Copies (Pair left right block)
namespace Continuum.Mixer

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def anti : H →L[ℂ] Pair H := left - right

def turn (U : H →L[ℂ] H) : Pair H →L[ℂ] Pair H :=
  1 + (1/2:ℂ) • embed anti (U - 1)

def UnitaryMap (U : H →L[ℂ] H) : Prop :=
  (∀ x, adjoint U (U x) = x) ∧ (∀ x, U (adjoint U x) = x)

theorem unit_inner {U : H →L[ℂ] H} (d : UnitaryMap U) (x y : H) :
    ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [← adjoint_inner_right U,d.1]

theorem unit_norm {U : H →L[ℂ] H} (d : UnitaryMap U) : ‖U‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),unit_inner d,inner_self_eq_norm_sq]

omit [CompleteSpace H] in
theorem anti_norm : ‖anti (H := H)‖ ≤ 2 := by
  unfold anti
  refine le_trans (norm_sub_le (left (H := H)) right) ?_
  have k (L : H →L[ℂ] Pair H) (e : ∀ x y, ⟪L x,L y⟫_ℂ = ⟪x,y⟫_ℂ) : ‖L‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),e,inner_self_eq_norm_sq]
  simpa only [one_add_one_eq_two] using add_le_add (k left Copies.first) (k right Copies.second)

theorem diff (x : Pair H) : adjoint anti x = x.fst - x.snd := by
  rw [anti,map_sub,sub_apply,Copies.fst,Copies.snd]

theorem twice (x : H) : adjoint anti (anti x) = x + x := by
  rw [diff,anti,sub_apply,sub_fst,sub_snd]
  change x - 0 - (0 - x) = _
  abel

theorem apply (U : H →L[ℂ] H) (x : Pair H) :
    turn U x = x + (1/2:ℂ) • anti (U (adjoint anti x) - adjoint anti x) := rfl

theorem interchange (U : H →L[ℂ] H) (x : Pair H) :
    adjoint anti (turn U x) = U (adjoint anti x) := by
  rw [apply,map_add,map_smul,twice]
  module

theorem multiply (U V : H →L[ℂ] H) (x : Pair H) :
    turn U (turn V x) = turn (U ∘L V) x := by
  rw [apply U,interchange,apply,apply,comp_apply]
  simp only [map_sub]
  module

theorem adj (U : H →L[ℂ] H) : adjoint (turn U) = turn (adjoint U) := by
  rw [turn,map_add,adjoint_one,map_smulₛₗ,embed,adjoint_comp,adjoint_comp,
    adjoint_adjoint,map_sub,adjoint_one,comp_assoc]
  rw [map_div₀,map_one,map_ofNat]
  rfl

theorem unit {U : H →L[ℂ] H} (d : UnitaryMap U) : UnitaryMap (turn U) := by
  constructor <;> intro x <;> rw [adj,multiply,apply,comp_apply]
  · rw [d.1,sub_self,map_zero,smul_zero,add_zero]
  rw [d.2,sub_self,map_zero,smul_zero,add_zero]

theorem first (U : H →L[ℂ] H) (x : Pair H) :
    (turn U x).fst = x.fst + (1/2:ℂ) • (U (x.fst-x.snd) - (x.fst-x.snd)) := by
  rw [apply,diff,add_fst,smul_fst,anti,sub_apply,sub_fst]
  change _ + _ • (_ - (0:H)) = _
  rw [sub_zero]
  rfl

theorem second (U : H →L[ℂ] H) (x : Pair H) :
    (turn U x).snd = x.snd - (1/2:ℂ) • (U (x.fst-x.snd) - (x.fst-x.snd)) := by
  rw [apply,diff,add_snd,smul_snd,anti,sub_apply,sub_snd]
  change _ + _ • ((0:H) - _) = _
  rw [zero_sub,smul_neg,← sub_eq_add_neg]
  rfl

end Continuum.Mixer
