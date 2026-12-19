module

public import Dipolar.RunLength

/-!
# Inverse-cube tails

The lower rational approximation has consecutive difference
4x/(4x⁴+1) at x = n+1. Only a positive remainder of order
x⁻⁷ is dropped. The upper approximation telescopes once more.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal boxAt)
open Dipolar.RunSeries (line)
open Dipolar.RunSite (price)
open Dipolar.StaggeredSelection (zetaThree cube)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.WallProfile (wall)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open scoped Classical
open Dipolar.RunEnergy (expense U)
open Dipolar.RunEnergy (tail)
open Filter Topology
namespace Dipolar.CubeBounds

def lo (n : ℕ) := 1 / (2*(n:ℝ)*(n+1)+1)
def hi (n : ℕ) := 1 / (2*(n:ℝ)*(n+1))

theorem minor (n : ℕ) : lo n - lo (n+1) ≤ cube (n+1) := by
  unfold lo cube
  push_cast
  field_simp
  linarith only

theorem major {n : ℕ} (p : 0 < n) : cube (n+1) ≤ hi n - hi (n+1) := by
  unfold hi cube
  push_cast
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem lower (n : ℕ) : lo n ≤ tail n := by
  have t : Tendsto lo atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Eventually.of_forall fun k => by unfold lo; positivity
    · filter_upwards [eventually_gt_atTop 0] with k hk
      unfold lo
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have h : 0 ≤ tail n - lo n := by
    rw [← sub_zero (0:ℝ)]
    apply le_of_tendsto (RunLength.vanishes.sub t)
    filter_upwards [eventually_ge_atTop n] with k hk
    change tail k - lo k ≤ tail n - lo n
    induction k,hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      rw [RunLength.delta]
      linarith only [ih,minor k]
  exact sub_nonneg.mp h

theorem upper {n : ℕ} (p : 0 < n) : tail n ≤ hi n := by
  have b (k : ℕ) (e : n ≤ k) : tail n - hi n ≤ tail k - hi k := by
    induction k,e using Nat.le_induction with
    | base => exact le_rfl
    | succ k g ih =>
      rw [RunLength.delta]
      linarith only [ih,major (p.trans_le g)]
  apply sub_nonpos.mp
  apply ge_of_tendsto RunLength.vanishes
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (b k hk).trans (sub_le_self _ (by unfold hi; positivity))

theorem enclosure : 120205/100000 < zetaThree ∧ zetaThree < 120208/100000 := by
  have a := lower 12
  have b := upper (by decide : 0 < 12)
  norm_num [lo,hi,RunEnergy.tail,sum_range_succ,cube] at a b
  constructor <;> linarith only [a,b]

theorem has_tail (n : ℕ) : HasSum (fun k : ℕ => cube (k+n+1)) (tail n) := by
  refine (hasSum_nat_add_iff (f := fun k => cube (k+1)) n).mpr ?_
  rw [RunEnergy.tail,sub_add_cancel]
  exact RunLength.hasSum

theorem bound {n : ℕ} (a : 2 ≤ n) :
    ∑ k ∈ range n, tail k ≤ zetaThree + (zetaThree - 1) + 1/4 - 1/(2*(n:ℝ)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm 2 n]
  clear a
  induction n with
  | zero =>
    norm_num [sum_range_succ,RunEnergy.tail,cube]
    linarith
  | succ n ih =>
    rw [sum_range_succ]
    have e := upper (show 0 < n+1+1 by omega)
    have g : hi (n+1+1) = 1/(2*(↑(n+1+1:ℕ):ℝ)) - 1/(2*(↑(n+1+1+1:ℕ):ℝ)) := by
      unfold hi
      push_cast
      field_simp
      ring
    rw [g] at e
    linarith only [ih,e]

end Dipolar.CubeBounds
