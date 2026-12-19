module

public import Dipolar.RunEnergy

/-!
# The minimizing lengths of a straight edge interval

Strict decrease of the inverse-cube tail allows either one minimizing
integer or two consecutive minimizing integers. The minimizing set is
independent of the exchange.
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
namespace Dipolar.RunLength

variable {w n i j : ℕ} {J : ℝ}

theorem hasSum : HasSum (fun k : ℕ => cube (k+1)) zetaThree := by
  have s : Summable cube := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)
  have a := (summable_nat_add_iff 1).mpr s
  rw [zetaThree,s.tsum_eq_zero_add,show cube 0 = 0 by norm_num [cube],zero_add]
  exact a.hasSum

theorem vanishes : Tendsto tail atTop (𝓝 0) := by
  unfold RunEnergy.tail
  simpa only [sub_self] using
    (tendsto_const_nhds (x := zetaThree) (f := atTop)).sub hasSum.tendsto_sum_nat

theorem delta (n : ℕ) : tail (n+1) = tail n - cube (n+1) := by
  rw [tail,tail,sum_range_succ]; ring

theorem strict : StrictAnti tail := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [delta]
  have a : 0 < cube (n+1) := by unfold cube; positivity
  exact sub_lt_self _ a

theorem exists_length (a : 0 < w) : ∃ n, 0 < n ∧ 4*tail n ≤ line w := by
  have t := vanishes.eventually (gt_mem_nhds (show 0 < line w / 4 by
    exact div_pos (RunSeries.positive a) (by norm_num)))
  obtain ⟨k,d,e⟩ := ((eventually_gt_atTop 0).and t).exists
  exact ⟨k,d,by change tail k < line w / 4 at e; linarith⟩

def first (w : ℕ) := if a : 0 < w then Nat.find (exists_length a) else 1
def E (w : ℕ) (J : ℝ) := U w J (first w)
def lengths (w : ℕ) : Finset ℕ :=
  if 4*tail (first w) = line w then {first w,first w + 1} else {first w}

theorem positive (w : ℕ) : 0 < first w := by
  unfold first
  split
  · next a => exact (Nat.find_spec (exists_length a)).1
  · decide

theorem test (a : 0 < w) : 4*tail (first w) ≤ line w := by
  rw [first,dite_eq_left a]
  exact (Nat.find_spec (exists_length a)).2

theorem fails (a : 0 < w) (p : 0 < i) (b : i < first w) : line w < 4*tail i := by
  rw [first,dite_eq_left a] at b
  exact lt_of_not_ge (fun e => Nat.find_min (exists_length a) b ⟨p,e⟩)

theorem identify (a : 0 < w) (p : 0 < n) (u : 4*tail n ≤ line w)
    (l : n = 1 ∨ line w < 4*tail (n-1)) : first w = n := by
  have f : first w ≤ n := by
    rw [first,dite_eq_left a]
    exact Nat.find_min' (exists_length a) ⟨p,u⟩
  have q := positive w
  by_contra d
  rcases l with l|l
  · omega
  have b := strict.antitone (by omega : first w ≤ n-1)
  linarith only [b,test a,l]

theorem before (a : 0 < w) (p : 0 < i) (b : i < j) (c : j ≤ first w) (J : ℝ) :
    U w J j < U w J i := by
  induction j,b using Nat.le_induction with
  | base =>
    rw [RunEnergy.succ]
    linarith only [fails a p c]
  | succ j g ih =>
    rw [RunEnergy.succ]
    linarith only [fails a (by omega : 0 < j) c,ih (by omega)]

theorem after (a : 0 < w) (b : first w < i) (c : i < j) (J : ℝ) :
    U w J i < U w J j := by
  induction j,c using Nat.le_induction with
  | base =>
    rw [RunEnergy.succ]
    linarith only [strict b,test a]
  | succ j g ih =>
    rw [RunEnergy.succ]
    linarith only [strict (by omega : first w < j),test a,ih]

theorem minimum (a : 0 < w) (p : 0 < n) (J : ℝ) :
    E w J ≤ U w J n ∧ (U w J n = E w J ↔ n ∈ lengths w) := by
  have t := test a
  have d := RunEnergy.succ w J (first w)
  unfold E lengths
  rcases lt_trichotomy n (first w) with b | rfl | b
  · have g := before a p b le_rfl J
    refine ⟨g.le,iff_of_false g.ne' ?_⟩
    split <;> simp only [mem_insert,mem_singleton] <;> omega
  · exact ⟨le_rfl,by split <;> simp⟩
  rcases eq_or_lt_of_le (show first w + 1 ≤ n from b) with rfl|e
  · refine ⟨by linarith only [d,t],?_⟩
    split
    · next h => simp [show U w J (first w+1) = U w J (first w) by linarith only [d,h]]
    · next h => exact iff_of_false (fun r => h (by linarith only [r,d])) (by simp)
  · have g := after a (Nat.lt_succ_self _) e J
    have h : U w J (first w) < U w J n := by linarith only [d,t,g]
    refine ⟨h.le,iff_of_false h.ne' ?_⟩
    split <;> simp only [mem_insert,mem_singleton] <;> omega

theorem multiplicity (w : ℕ) :
    (lengths w).card = if 4*tail (first w) = line w then 2 else 1 := by
  unfold lengths
  split <;> simp

theorem increment (w n : ℕ) (J K : ℝ) : U w J n - U w K n = 4*(J-K) := by
  unfold U; ring

theorem decline (a : 0 < w) (p : 0 < n) (J : ℝ) : U (w+1) J n < U w J n := by
  refine add_lt_add_right ?_ _
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
  intro k _
  exact sub_lt_sub_right (RunSeries.decrease a) _

theorem wider (a : 0 < w) (J : ℝ) : E (w+1) J < E w J :=
  ((minimum (Nat.succ_pos _) (positive w) J).1).trans_lt (decline a (positive w) J)

end Dipolar.RunLength
