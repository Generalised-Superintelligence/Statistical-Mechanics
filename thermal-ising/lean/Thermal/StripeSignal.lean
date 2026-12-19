module

public import Thermal.Kink

/-!
# Signal of the stripe and staggered stripe families

Use Euclidean division on the whole lattice, including negative sites.
The spins have a period of 2h. The bond products already repeat on the
h-cell, where one bond per row crosses each vertical edge.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open Thermal.Cuts Thermal.Specification Thermal.Grid Thermal.Pure Thermal.WeakLimit
open Thermal.ExchangeBox Thermal.SquareSignal Thermal.Periodic
namespace Thermal.StripeSignal

def phase (h : ℕ) (stagger : Bool) (i : Plane) :=
  i 0 / (h : ℤ) + if stagger then i 1 else 0

def stripe (h : ℕ) (stagger : Bool) : State :=
  fun i => decide (phase h stagger i % 2 = 1)

def vertical (stagger : Bool) : ℝ := if stagger then -1 else 1

def value (h : ℕ) (stagger : Bool) := 1 + vertical stagger - 2 / (h : ℝ)

variable {h : ℕ} (pos : 0 < h) (t : Bool)

theorem pair_eq (h : ℕ) (t : Bool) (i j : Plane) :
    pair (stripe h t) i j = if (phase h t i - phase h t j) % 2 = 0 then 1 else -1 := by
  unfold pair sign stripe
  simp only [decide_eq_true_eq]
  split <;> split <;> split <;> norm_num
  all_goals omega

include pos

theorem phase_shift (i a : Plane) :
    phase h t (i + h • a) = phase h t i + (a 0 + if t then (h:ℤ)*a 1 else 0) := by
  have hn : (h:ℤ) ≠ 0 := by omega
  simp only [phase,Pi.add_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul,Int.add_mul_ediv_left _ _ hn]
  split <;> ring

theorem repeats_stripe : Repeats (2*h) (stripe h t) := by
  intro i a
  rw [mul_comm 2 h,mul_smul]
  unfold stripe
  rw [phase_shift pos]
  simp only [Pi.smul_apply,two_smul]
  split <;> congr 1 <;> apply propext <;> simp only [mul_add,add_zero] <;> omega

theorem repeats_bonds (i j a : Plane) :
    pair (stripe h t) (i+h • a) (j+h • a) = pair (stripe h t) i j := by
  rw [pair_eq,pair_eq,phase_shift pos,phase_shift pos,add_sub_add_right_eq_sub]

theorem half_period : Repeats h (signal (stripe h t)) := by
  intro i a
  unfold signal
  congr 1
  apply sum_congr rfl
  intro z _
  rw [add_sub_right_comm,repeats_bonds pos]

def first (pos : 0 < h) : Fin h := ⟨0,pos⟩
def last : Fin h := ⟨h-1,Nat.sub_lt pos (by norm_num)⟩

private theorem left_step (j : Fin h) :
    ((j.val:ℤ) - 1) / (h:ℤ) = if j = first pos then -1 else 0 := by
  split
  · rename_i hj
    subst j
    have h₁ := Int.add_mul_ediv_left ((h:ℤ)-1) (-1) (show (h:ℤ) ≠ 0 by omega)
    rw [Int.ediv_eq_zero_of_lt (a := (h:ℤ)-1) (b := h) (by omega) (by omega)] at h₁
    rw [show (h:ℤ)-1 + (h:ℤ)*(-1) = -1 by ring] at h₁
    simpa [first] using h₁
  · rename_i hj
    have : j.val ≠ 0 := fun e => hj (Fin.ext e)
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private theorem right_step (j : Fin h) :
    ((j.val:ℤ) + 1) / (h:ℤ) = if j = last pos then 1 else 0 := by
  split
  · rename_i hj
    have : (j.val:ℤ)+1 = h := by rw [hj]; simp only [last]; omega
    rw [this,Int.ediv_self (by omega)]
  · rename_i hj
    have : j.val ≠ h-1 := fun e => hj (Fin.ext e)
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem cell_signal (i : Box 2 h) :
    signal (stripe h t) (loc i) = 1 + vertical t -
      (if i 0 = first pos then 1 else 0) - (if i 0 = last pos then 1 else 0) := by
  have u : ((i 0).val:ℤ) / (h:ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  unfold signal steps
  rw [sum_insert (by decide), sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [pair_eq,phase,loc,Pi.sub_apply,Pi.add_apply,east,north,Matrix.cons_val_zero,
    Matrix.cons_val_one,sub_neg_eq_add,sub_zero,add_zero,u,left_step pos,right_step pos]
  unfold vertical
  cases t <;> split_ifs <;> norm_num <;> omega

omit pos in
private theorem column (j : Fin h) :
    (∑ i : Box 2 h, if i 0 = j then (1:ℝ) else 0) = h := by
  let e : (Fin h × Fin h) ≃ Box 2 h :=
    { toFun := fun p => ![p.1,p.2]
      invFun := fun i => (i 0,i 1)
      left_inv := by intro p; rfl
      right_inv := by intro i; ext k; fin_cases k <;> rfl }
  rw [← e.sum_comp,Fintype.sum_prod_type]
  change (∑ k : Fin h, ∑ _ : Fin h, if k = j then (1:ℝ) else 0) = h
  rw [sum_comm]
  simp

theorem signal_mean : average (signal (stripe h t)) (2*h) = value h t := by
  rw [period_average (half_period pos t) (by norm_num)]
  unfold average
  simp_rw [cell_signal pos t]
  rw [sum_sub_distrib,sum_sub_distrib,column,column,sum_const,card_univ,nsmul_eq_mul,count]
  unfold value
  have hp : (h:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem gap : value (h+1) t - value h t = 2 / ((h:ℝ) * (h+1)) := by
  unfold value
  push_cast
  have hp : (h:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem stripe_jump {β s J ε δ : ℝ} (hs : ((2:ℕ):ℝ) < s) (temp : 0 < β)
    {μ ν : Law Plane} (g₀ : IsGibbs (inversePower hs J) β μ)
    (g₁ : IsGibbs (inversePower hs J) β ν)
    (p₀ : ∀ i, errorAt (stripe h t) i μ ≤ ε)
    (p₁ : ∀ i, errorAt (stripe (h+1) t) i ν ≤ δ) :
    β * (2 / ((h:ℝ)*(h+1)) - 8 * (ε+δ)) ≤
      derivWithin (pressure s β) (Set.Ioi J) J - derivWithin (pressure s β) (Set.Iio J) J := by
  have bound := Kink.jump hs temp g₀ g₁ p₀ p₁ (by positivity) (by positivity)
    (repeats_stripe pos t) (repeats_stripe (Nat.succ_pos h) t)
  rw [signal_mean (Nat.succ_pos h), signal_mean pos,gap pos] at bound
  exact bound

end Thermal.StripeSignal
