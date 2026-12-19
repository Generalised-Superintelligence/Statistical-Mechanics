module

public import Dipolar.BondRounding

/-!
# A quantitative spacing law for the two cheapest edge lengths
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.RunEnergy (U tail)
open Dipolar.RunLength (E first)
open Dipolar.RunSeries (line)
open Dipolar.FoldedRotation (wave UniformLaw)
open scoped Classical
open Dipolar.LengthScale
open Dipolar.RunnerUp (second gap)
open Dipolar.BondRounding
namespace Dipolar.LengthSpacing

variable {w : ℕ}

/-- The central difference and the level spacing agree unless one of the
two outer bonds is even cheaper. The outer bonds are bounded below by
one unit, up to the same error as the central bond. -/
theorem estimate (h : 500 ≤ center w) :
    |scale w * gap w - wave (center w)| ≤ error w := by
  have m : abs (|bond w (base w)| - wave (center w)) ≤ error w := by
    have t : wave (center w) = |signed w| := by rw [wave,signed,abs_sub_comm]
    rw [t]
    exact (abs_abs_sub_abs_le _ _).trans (middle h)
  have g := abs_le.mp m
  have r := (FoldedRotation.range (center w)).2
  have l := large h
  have p := factor (width h)
  have B : scale w * gap w ≤ |bond w (base w)| := by
    rcases BondRounding.round h with b|b
    · apply le_trans _ (le_abs_self _)
      have e := RunnerUp.right w
      rw [b] at e
      exact mul_le_mul_of_nonneg_left e p.le
    apply le_trans _ (neg_le_abs _)
    rw [bond,← mul_neg]
    apply mul_le_mul_of_nonneg_left _ p.le
    have e := RunnerUp.left (show 1 < first w by omega)
    rwa [b,Nat.add_sub_cancel] at e
  refine abs_le.mpr ⟨?_,by linarith only [B,g]⟩
  have u := RunnerUp.nonneg (width h)
  have k := mul_nonneg p.le u
  have lhs : scale w * gap w = -bond w (first w - 1) ∨
      scale w * gap w = bond w (first w) := by
    have d := BondRounding.round h
    rcases RunnerUp.alternatives (show 1 < first w by omega) with t|t
    · left; rw [t,mul_neg]; rfl
    · right; rw [t]; rfl
  rcases BondRounding.round h with b|b
  · rw [b] at lhs
    rcases lhs with t|t
    · linarith only [t,left h,r]
    rw [← t,abs_of_nonneg k] at g
    linarith only [g]
  rw [b,Nat.add_sub_cancel] at lhs
  rcases lhs with t|t
  · rw [abs_of_nonpos (show bond w (base w) ≤ 0 by linarith only [k,t])] at g
    linarith only [g,t]
  linarith only [r,t,right h]

theorem small_gap (h : 500 ≤ center w) : gap w < 1/1000 := by
  have G := (abs_le.mp (estimate h)).2
  have b := (FoldedRotation.range (center w)).2
  have p : (500:ℝ)^3/2 ≤ scale w := by unfold scale; gcongr
  by_contra! e
  linarith only [G,b,small h, mul_le_mul p e (by norm_num) (factor (width h)).le]

theorem convergence :
    Tendsto (fun w => scale w * gap w - wave (center w)) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (201:ℝ))).div_atTop grows) (Eventually.of_forall fun _ => abs_nonneg _)
    ((grows.eventually (eventually_ge_atTop 500)).mono fun _ hw => estimate hw)

/-- Sample widths 3 through n+2, counting each width once. -/
theorem law :
    UniformLaw (fun k => a^3/2 * (↑(k+3:ℕ):ℝ)^3 * gap (k+3)) := by
  refine FoldedRotation.perturb (x := 3*a) irrational ?_
  refine (convergence.comp (tendsto_add_atTop_nat 3)).congr (fun k => ?_)
  simp only [Function.comp_apply,normalization,center,Nat.cast_add,Nat.cast_ofNat]
  ring_nf

end Dipolar.LengthSpacing
