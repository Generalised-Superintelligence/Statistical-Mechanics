module

public import Dipolar.MixedEstimate

/-!
# The interval minimizes the weighted boundary of a finite subset of ℤ
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open Dipolar.RectangleFlip (reversal)
open Dipolar.MixedBudget (Weights valid Pays signal)
open Dipolar.LocalTriangle (localCost test axial)
open scoped Classical
open Dipolar.MixedAxis (reserve turn fee)
open Dipolar.MixedTile (tile)
open Thermal.Mixed (Row)
open Dipolar.MixedStripe (diff row heights columns widen extend)
open Dipolar.MixedHeights (energy)
open Dipolar.MixedWeights (Admissible score charge)
open Dipolar.MixedRedistribution (prices grid)
open Dipolar.RunEnergy (expense)
open Dipolar.SingleColumn (vertical)
open Dipolar.ColumnCriterion (Test)
open Dipolar.RunLength (E)
namespace Dipolar.MixedRank

def missing (S : Finset ℤ) (k : ℕ) := S.filter (fun x => x - (↑(k+1:ℕ) : ℤ) ∉ S)

def Decreasing (K : ℕ) (c : ℕ → ℝ) :=
  ∀ i j, i ≤ j → j < K → c j ≤ c i

variable {c : ℕ → ℝ} {K : ℕ}

theorem initial (u : ∀ i < K, 0 ≤ c i) (v : Decreasing K c)
    {T : Finset ℕ} {m : ℕ} (p : T ⊆ range K) (q : T.card ≤ m) :
    ∑ i ∈ T, c i ≤ ∑ i ∈ range K with i < m, c i := by
  by_cases h : m < K
  · have f : (range K).filter (fun i => i < m) = range m := by ext;simp;omega
    rw [f]
    calc
      ∑ i ∈ T, c i = ∑ i ∈ T, (c i - c m) + T.card * c m := by
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
        ring
      _ ≤ ∑ i ∈ range m, (c i - c m) + (range m).card * c m := by
        apply add_le_add
        · have a : ∑ i ∈ T, (c i - c m) ≤ ∑ i ∈ T ∩ range m, (c i - c m) := by
            rw [← sum_sdiff (f:=fun i => c i - c m) (inter_subset_left : T ∩ range m ⊆ T)]
            apply add_le_of_nonpos_left
            apply sum_nonpos
            intro i e
            obtain ⟨r,s⟩ := mem_sdiff.mp e
            have t := mem_range.mp (p r)
            exact sub_nonpos.mpr (v _ _ (by simp [r] at s; omega) t)
          exact a.trans (sum_le_sum_of_subset_of_nonneg inter_subset_right fun i e _ =>
            sub_nonneg.mpr (v _ _ (mem_range.mp e).le h))
        rw [card_range]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast q) (u _ h)
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul];ring
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun i e _ => u i (mem_range.mp (mem_filter.mp e).1)
    intro i e
    exact mem_filter.mpr ⟨p e,by have := mem_range.mp (p e);omega⟩

theorem extra (u : ∀ i < K, 0 ≤ c i) (v : Decreasing K c)
    (S : Finset ℤ) (a : ℤ) :
    (∑ i ∈ range K with ¬i < S.card, c i) ≤
      ∑ i ∈ range K with a - (↑(i+1:ℕ) : ℤ) ∉ S, c i := by
  have b := sum_filter_add_sum_filter_not (range K) (fun i => i < S.card) c
  have d := sum_filter_add_sum_filter_not (range K) (fun i => a - (↑(i+1:ℕ) : ℤ) ∈ S) c
  have z : ((range K).filter fun i => a - (↑(i+1:ℕ) : ℤ) ∈ S).card ≤ S.card :=
    card_le_card_of_injOn (fun i => a - (↑(i+1:ℕ) : ℤ)) (fun _ e => (mem_filter.mp e).2)
      (by intro i _ j _ f;dsimp at f;omega)
  linarith only [b,d,initial u v (filter_subset _ _) z]

theorem successor (S : Finset ℤ) (a : ℤ) (h : ∀ x ∈ S, x < a) (k : ℕ) :
    ((missing (insert a S) k).card : ℝ) = (missing S k).card +
      if a - (↑(k+1:ℕ) : ℤ) ∉ S then 1 else 0 := by
  have ha : a ∉ S := fun e => lt_irrefl _ (h _ e)
  have e : (insert a S).filter (fun x => x - (↑(k+1:ℕ) : ℤ) ∉ insert a S) =
      (insert a S).filter (fun x => x - (↑(k+1:ℕ) : ℤ) ∉ S) := by
    ext x
    simp only [mem_filter, mem_insert]
    have f : x ∈ S → x < a := h _
    grind
  unfold missing
  rw [e,filter_insert]
  split
  · rw [card_insert_of_notMem (fun t => ha (mem_filter.mp t).1),Nat.cast_succ]
  simp

theorem interval (u : ∀ i < K, 0 ≤ c i) (v : Decreasing K c)
    (S : Finset ℤ) :
    ∑ i ∈ range K, c i * (min (i+1) S.card : ℕ) ≤
      ∑ i ∈ range K, c i * (missing S i).card := by
  induction S using Finset.induction_on_max with
  | empty => simp [missing]
  | insert a S h ih =>
    have p : a ∉ S := fun e => lt_irrefl _ (h _ e)
    have t (k : ℕ) : (min (k+1) (S.card+1) : ℕ) =
        min (k+1) S.card + (if ¬k < S.card then 1 else 0) := by split <;> omega
    simp_rw [card_insert_of_notMem p,t,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      successor S a h,mul_add,mul_ite,mul_one,mul_zero]
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
    exact add_le_add ih (extra u v S a)

theorem outside (u : ∀ i < K, 0 ≤ c i) (v : Decreasing K c)
    (g : Row) :
    2 * (∑ i ∈ range K, c i * (min (i+1) g.sites.card : ℕ)) ≤
      ∑ i ∈ range K, c i * g.jump (↑(i+1:ℕ)) := by
  apply le_trans (mul_le_mul_of_nonneg_left (interval u v g.sites) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun i e => ?_
  have f : missing g.sites i = g.sites \ g.move (↑(i+1:ℕ)) := by
    ext x
    simp [missing, g.moved]
  rw [f,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.outside _) (u i (mem_range.mp e))

theorem selected (g : Row) (C : Finset ℤ) : ∑ x ∈ C, g.value x ^ 2 =
    ((C ∩ g.sites).card : ℝ) := by
  have f (x : ℤ) : g.value x ^ 2 = if x ∈ g.sites then (1:ℝ) else 0 := by
    by_cases e : x ∈ g.sites
    · simp [e,g.on_sites x e]
    simp [e,g.off_sites x e]
  have d : C.filter (fun x => x ∈ g.sites) = C ∩ g.sites := by ext;simp
  simp_rw [f]
  rw [← sum_filter,d]
  simp

def rate (K Q : ℕ) (c : ℕ → ℝ) := 2 * ∑ i ∈ range K, c i * (min (i+1) Q : ℕ)

theorem weighted (u : ∀ i < K, 0 ≤ c i) (v : Decreasing K c) (g : Row)
    (C : Finset ℤ) (p : 0 < C.card) {W : ℝ}
    (d : W * C.card ≤ rate K C.card c) :
    W * ∑ x ∈ C, g.value x ^ 2 ≤ ∑ i ∈ range K, c i * g.jump (↑(i+1:ℕ)) := by
  rw [selected]
  apply le_trans _ (outside u v g)
  apply le_of_mul_le_mul_right _ (by exact_mod_cast p : (0:ℝ) < C.card)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right d (Nat.cast_nonneg _)).trans ?_
  unfold rate
  rw [mul_assoc,mul_assoc, sum_mul, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i e => ?_
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (u i (mem_range.mp e))
  have t : min (i+1) C.card * (C ∩ g.sites).card ≤ min (i+1) g.sites.card * C.card := by
    rcases le_total (i+1) g.sites.card with t | t
    · rw [min_eq_left t]
      exact Nat.mul_le_mul (min_le_left ..) (card_le_card inter_subset_left)
    rw [min_eq_right t,mul_comm]
    exact Nat.mul_le_mul (card_le_card inter_subset_right) (min_le_right ..)
  exact_mod_cast t

end Dipolar.MixedRank
