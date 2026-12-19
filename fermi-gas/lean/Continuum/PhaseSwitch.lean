module

public import Continuum.PhaseDefect

/-!
# Switching two cuts using a phase marker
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
namespace Continuum.PhaseSwitch

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U X Y Z : H →L[ℂ] H}

structure Marker (U X Y Z : H →L[ℂ] H) : Prop where
  unit : UnitaryMap U
  plus : ∀ x, U (X x) = X x
  minus : ∀ x, U (Y x) = -Y x
  readX : ∀ x, X (U x) = X x
  readY : ∀ x, Y (U x) = -Y x
  free : ∀ x, U (Z x) = Z (U x)

/-- No separation of the conditioning set Z is required. -/
theorem intertwine (d : Marker U X Y Z) :
    turn U ∘L block (X+Y+Z) Z = block (X+Z) (Y+Z) ∘L turn U := by
  apply ContinuousLinearMap.ext
  intro x
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change WithLp.fst _ = WithLp.fst _
    simp only [comp_apply,Mixer.first,Copies.action,toLp_fst,toLp_snd,add_apply,
      map_sub,map_add,map_smul,d.plus,d.minus,d.readX,d.free]
    module
  change WithLp.snd _ = WithLp.snd _
  simp only [comp_apply,Mixer.second,Copies.action,toLp_fst,toLp_snd,add_apply,
    map_sub,map_add,map_smul,d.plus,d.minus,d.readY,d.free]
  module

theorem cut (X Y K : H →L[ℂ] H) :
    block (embed X K) (embed Y K) = embed (block X Y) (block K K) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [embed,embed,embed,Copies.adj]
  simp only [comp_apply,Copies.action,toLp_fst,toLp_snd]

theorem merge (U V K : H →L[ℂ] H) : embed U (embed V K) = embed (U ∘L V) K := by
  simp only [embed,adjoint_comp,comp_assoc]

theorem difference (U M N K : H →L[ℂ] H) (d : UnitaryMap U) (i : U ∘L N = M ∘L U) :
    embed U (embed N K) - embed M K = M ∘L PhaseDefect.comm U K ∘L adjoint (M ∘L U) := by
  rw [merge,i,embed,embed,adjoint_comp]
  apply ContinuousLinearMap.ext
  intro x
  simp only [PhaseDefect.comm,comp_apply,sub_apply,map_sub,d.2]

/-- The operator identity behind a mixed trace, including all its null spaces. -/
theorem defect (d : Marker U X Y Z) (K : H →L[ℂ] H) :
    embed (turn U) (block (embed (X+Y+Z) K) (embed Z K)) -
      block (embed (X+Z) K) (embed (Y+Z) K) =
    block (X+Z) (Y+Z) ∘L PhaseDefect.comm (turn U) (block K K) ∘L
      adjoint (block (X+Z) (Y+Z) ∘L turn U) := by
  rw [cut,cut (X+Z)]
  exact difference _ _ _ _ (Mixer.unit d.unit) (intertwine d)

theorem bound (d : Marker U X Y Z) (K : H →L[ℂ] H)
    (x : ‖X+Z‖ ≤ 1) (y : ‖Y+Z‖ ≤ 1) {q M : ℝ} (h : Cost (PhaseDefect.comm U K) q M) :
    Cost (embed (turn U) (block (embed (X+Y+Z) K) (embed Z K)) -
      block (embed (X+Z) K) (embed (Y+Z) K)) q (2^q*M) := by
  rw [defect d]
  have j := Copies.norm _ _ x y
  exact RankBound.sandwich (PhaseDefect.cost _ _ h) _ _ j
    ((opNorm_comp_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) j).trans
      (Mixer.unit_norm (Mixer.unit d.unit))))

end Continuum.PhaseSwitch
