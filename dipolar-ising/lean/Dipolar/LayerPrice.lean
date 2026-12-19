module

public import Dipolar.LayerEnergy

/-!
# Bounding the interaction with a set of occupied columns
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open Dipolar.MixedStripe (columns heights)
open Dipolar.RunSite (price)
open Dipolar.RunEnergy (expense)
open Dipolar.RunLength (E)
open Dipolar.PatternTable (run)
open scoped Classical
open Real
open Dipolar.LayerCount (overlap loss runs)
open Dipolar.LayerMoment (debit)
open Dipolar.LayerKernel (line pair defect)
open Dipolar.LayerRows (F G plane flat parallel)
open Dipolar.LayerEnergy (priceOf)
namespace Dipolar.LayerPrice

def H (n : ℕ) := ∑ r ∈ range n, 1 / ((r:ℝ)+1)

def extra (N : ℕ) (d : ℤ) :=
  ∑ r ∈ range N, if d = (↑(r+1:ℕ) : ℤ) then 1 / ((r:ℝ)+1) - 1 / N else 0

variable {N w h : ℕ} {i j : ℤ} {A : Finset Site} {C : Finset ℤ}

theorem mono : Monotone H := by
  exact fun _ _ e => sum_le_sum_of_subset_of_nonneg (range_mono e) fun _ _ _ => by positivity

theorem succ (n : ℕ) : H (n+1) = H n + 1 / ((n:ℝ)+1) := sum_range_succ _ _

theorem nn (N : ℕ) (d : ℤ) : 0 ≤ extra N d := by
  refine sum_nonneg fun i e => ?_
  split
  · apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp e))
  exact le_rfl

theorem covered (n : 0 < N) {d : ℤ} (p : 0 < d) :
    1 / (d:ℝ) ≤ 1 / N + extra N d := by
  by_cases h : d ≤ N
  · have e : ∀ k ∈ range N, k ≠ d.toNat-1 → ¬ d = (↑(k+1:ℕ) : ℤ) := by
      intro k _ a;omega
    rw [extra,sum_eq_single_of_mem (d.toNat-1) (mem_range.mpr (by omega))
      (fun k t a => ite_eq_right (e k t a)),ite_eq_left (by omega)]
    have z : (↑(d.toNat-1:ℕ):ℝ)+1 = d := by
      exact_mod_cast (show (↑(d.toNat-1:ℕ):ℤ)+1 = d by omega)
    rw [z]
    linarith
  apply le_add_of_le_of_nonneg _ (nn _ _)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_of_not_ge h)

theorem majorant (p : 0 < N) (d : ℤ) (e : d ≠ 0) :
    debit d ≤ 1/N + extra N d + extra N (-d) := by
  rw [debit,ite_eq_right e]
  rcases lt_or_gt_of_ne e with a|a
  · rw [abs_of_neg (by exact_mod_cast a : (d:ℝ) < 0),← Int.cast_neg]
    linarith only [covered p (neg_pos.mpr a),nn N d]
  rw [abs_of_pos (by exact_mod_cast a : (0:ℝ) < d)]
  exact le_add_of_le_of_nonneg (covered p a) (nn ..)

theorem spread (p : 0 < N) (C : Finset ℤ) (f : ℤ → ℤ) (v : Function.Injective f) :
    ∑ i ∈ C, extra N (f i) ≤ H N - 1 := by
  unfold extra
  rw [sum_comm]
  have k : H N - 1 = ∑ r ∈ range N, (1 / ((r:ℝ)+1) - 1 / N) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,H]
    field_simp
  rw [k]
  refine sum_le_sum fun r e => ?_
  let c := (1 / ((r:ℝ)+1) - 1 / N)
  have a : 0 ≤ c := sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp e)))
  by_cases h : ∃ i ∈ C, f i = (↑(r+1:ℕ) : ℤ)
  · obtain ⟨i,b,g⟩ := h
    rw [sum_eq_single_of_mem i b (fun j _ d => ite_eq_right (fun y => d (v (y.trans g.symm)))),
      ite_eq_left g]
  push Not at h
  rw [sum_eq_zero (fun i b => ite_eq_right (h i b))]
  exact a

theorem uniform (p : 0 < N) (e : j ∈ C) :
    priceOf C j ≤ 1645/1000 + ((C.card:ℝ)-1)/N + 2*(H N - 1) := by
  have t := sum_le_sum (s:=C.erase j) (fun i d =>
    majorant p (j-i) (sub_ne_zero.mpr (mem_erase.mp d).1.symm))
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem e,
    Nat.cast_sub (card_pos.mpr ⟨j,e⟩),Nat.cast_one] at t
  rw [priceOf,← add_sum_erase _ _ e, sub_self,show debit 0 = 1645/1000 by norm_num [debit],
    div_eq_mul_one_div ((C.card:ℝ)-1)]
  linarith only [t,spread p (C.erase j) (fun i => j-i) (by intro a b e;dsimp at e;omega),
    spread p (C.erase j) (fun i => -(j-i)) (by intro a b e;dsimp at e;omega)]

def worst (n : ℕ) := 645/1000 + 2 * H (n-1)

theorem basic (e : j ∈ C) (t : 2 ≤ C.card) : priceOf C j ≤ worst C.card := by
  have z := uniform (show 0 < C.card-1 by omega) e
  have r : 0 < (C.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < C.card))
  rw [Nat.cast_sub (by omega : 1 ≤ C.card),Nat.cast_one,div_self r.ne'] at z
  unfold worst
  linarith only [z]

theorem apply_bound (a : 2 ≤ h) (k : w = h ∨ w = h+1)
    {b : ℝ} (r : b ≤ s h) (u : ∀ i ∈ columns A, priceOf (columns A) i ≤ b) :
    4 * (s h - b) * (columns A).card ≤ expense w (s h) A := by
  apply le_trans _ (LayerEnergy.lower (by omega) (s h) A)
  apply le_add_of_nonneg_of_le (LayerEnergy.flat_nn a k A)
  rw [mul_comm (4 * (s h - b)),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j e => ?_
  have l := LayerCount.positive (LayerRows.occupied.mpr e)
  have g := u j e
  apply le_trans _ (le_mul_of_one_le_right (by linarith only [r,g]) l)
  linarith only [g]

end Dipolar.LayerPrice
