module

public import Continuum.Mixer
public import Continuum.RankBound

/-!
# One scalar commutator controls both copies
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
open Continuum.Mixer (turn anti UnitaryMap)
open Continuum.RankBound (Cost)
namespace Continuum.PhaseDefect

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U K : H →L[ℂ] H)

def comm (U K : H →L[ℂ] H) := U ∘L K - K ∘L U

theorem diagonal (x : H) : block K K (anti x) = anti (K x) := by
  have r (y : H) : anti y = toLp 2 (y,-y) := by
    change toLp 2 (y,(0:H)) - toLp 2 ((0:H),y) = _
    simp [← WithLp.toLp_sub]
  rw [r,r,Copies.action,toLp_fst,toLp_snd,map_neg]

theorem reduce (x : Pair H) :
    adjoint anti (block K K x) = K (adjoint anti x) := by
  rw [Mixer.diff,Mixer.diff,Copies.action,toLp_fst,toLp_snd,map_sub]
  rfl

theorem commutator :
    comm (turn U) (block K K) = (1/2:ℂ) • embed anti (comm U K) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [comm,sub_apply,comp_apply,comp_apply,Mixer.apply,Mixer.apply,reduce,
    map_add,map_smul,diagonal,smul_apply,embed,comp_apply,comp_apply,comm,
    sub_apply,comp_apply,comp_apply]
  simp only [map_sub]
  module

omit [CompleteSpace H] in
theorem contraction {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {L : H →L[ℂ] G} (h : ‖L‖ ≤ 2) : ‖(1/2:ℂ) • L‖ ≤ 1 := by
  rw [norm_smul,norm_div]
  norm_num
  linarith

omit [CompleteSpace H] in
theorem half_norm : ‖(1/2:ℂ) • anti (H := H)‖ ≤ 1 :=
  contraction (Mixer.anti_norm (H := H))

theorem cost {q M : ℝ} (d : Cost (comm U K) q M) :
    Cost (comm (turn U) (block K K)) q (2^q * M) := by
  have v := RankBound.scale (RankBound.sandwich d ((1/2:ℂ) • anti) ((1/2:ℂ) • anti) half_norm half_norm) 2
  rw [commutator]
  rw [show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at v
  have e : (2:ℂ) • (((1/2:ℂ) • anti) ∘L comm U K ∘L adjoint ((1/2:ℂ) • anti)) =
      (1/2:ℂ) • embed anti (comm U K) := by
    rw [map_smulₛₗ,map_div₀,map_one,map_ofNat,smul_comp,comp_smul,comp_smul,smul_smul,smul_smul]
    norm_num [embed]
  rw [e] at v
  exact v

end Continuum.PhaseDefect
