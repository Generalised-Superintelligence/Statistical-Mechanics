module

public import Dipolar.LayerRows

/-!
# Controlling the difference between two-dimensional and layered energy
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
namespace Dipolar.LayerEnergy

def priceOf (C : Finset ℤ) (j : ℤ) := ∑ i ∈ C, debit (j-i)
def correction (w : ℕ) (A : Finset Site) (i j : ℤ) :=
  run w i * run w j * defect (j-i) (F A i) (F A j)
def charge (w : ℕ) (A : Finset Site) (j : ℤ) :=
  2 * ∑ i ∈ columns A, correction w A i j

variable {h w n : ℕ} {A : Finset Site} {C : Finset ℤ} {J : ℝ} {i j : ℤ}

theorem entry (w : ℕ) (J : ℝ) (A : Finset Site) (i j : ℤ) :
    run w i * run w j * LayerKernel.pair J (j-i) (F A i) (F A j) =
      overlap (F A i) (F A j) 0 * parallel w J i j - correction w A i j +
        if j = i then 2 * J * runs (F A i) else 0 := by
  rw [LayerKernel.split,parallel,correction]
  by_cases e : j = i
  · subst j
    rw [sub_self,ite_eq_left rfl,ite_eq_left rfl,WallProfile.square,LayerCount.self]
    ring
  rw [ite_eq_right e,ite_eq_right (sub_ne_zero.mpr e)]
  ring

theorem identity (p : 0 < w) (J : ℝ) (A : Finset Site) :
    expense w J A = flat w J A +
      ∑ j ∈ columns A, (4 * J * runs (F A j) - charge w A j) := by
  rw [LayerRows.expand p,LayerRows.level]
  simp_rw [entry,sum_add_distrib,sum_sub_distrib,sum_ite_eq']
  have k (i : ℤ) (e : i ∈ columns A) :
      (if i ∈ columns A then 2 * J * runs (F A i) else 0) = 2 * J * runs (F A i) :=
    ite_eq_left e
  unfold charge
  rw [← mul_sum (s:=columns A) (f:=fun j => ∑ i ∈ columns A, correction w A i j),
    sum_comm (f:=fun j i => correction w A i j)]
  rw [mul_sum (s:=columns A) (f:=fun i => ∑ j ∈ columns A, correction w A i j)]
  simp only [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i e => ?_
  rw [k i e,sum_sub_distrib]
  ring

theorem estimate (w : ℕ) (A : Finset Site) (j : ℤ) :
    |charge w A j| ≤ 4 * priceOf (columns A) j * runs (F A j) := by
  rw [charge,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by norm_num : (0:ℝ) ≤ 2))
  rw [priceOf,mul_sum,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  unfold correction
  have r (t : ℤ) : |run w t| = 1 := by unfold run;split <;> norm_num
  rw [abs_mul,abs_mul,r,r,one_mul,one_mul]
  linarith only [LayerKernel.bound (j-i) (F A i) (F A j)]

theorem lower (p : 0 < w) (J : ℝ) (A : Finset Site) :
    flat w J A + ∑ j ∈ columns A, 4 * (J-priceOf (columns A) j) * runs (F A j) ≤
      expense w J A := by
  rw [identity p]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  linarith only [(le_abs_self _).trans (estimate w A j)]

theorem stack (a : 2 ≤ h) (k : w = h ∨ w = h+1) (C : Finset ℤ)
    (l : C.Nonempty) (n : ℕ) (u : 0 < n) :
    0 ≤ n * plane w (s h) C + ∑ j ∈ C, (4 * s h + 4 * priceOf C j) := by
  let Y := Ico (0:ℤ) n
  let A := C ×ˢ Y
  have q : Y.Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  have b : columns A = C := by
    ext i
    simp [columns,A]
    exact fun _ => q
  have c : heights A = Y := by
    ext j
    simp [heights,A]
    exact fun _ => l
  have d (i : ℤ) (e : i ∈ C) : runs (F A i) = 1 := by
    rw [F,c,show Y.filter (fun t => (i,t) ∈ A) = Y by ext;simp [A,e]]
    exact LayerCount.interval _ u
  have z : flat w (s h) A = n * plane w (s h) C := by
    rw [flat,c]
    have o : ∑ t ∈ Y, plane w (s h) (G A t) = ∑ _t ∈ Y, plane w (s h) C := by
      refine sum_congr rfl fun t f => ?_
      rw [G,b,show C.filter (fun i => (i,t) ∈ A) = C by ext;simp [A,f]]
    rw [o,sum_const,nsmul_eq_mul,show Y.card = n by simp [Y]]
  have m := LayerRows.stable a k A
  rw [identity (by omega) (s h),b,z] at m
  refine m.trans (add_le_add le_rfl (sum_le_sum fun j e => ?_))
  have r := (neg_le_abs _).trans (estimate w A j)
  rw [b,d j e] at r
  rw [d j e]
  linarith only [r]

theorem minimum (a : 2 ≤ h) (k : w = h ∨ w = h+1) (C : Finset ℤ) :
    0 ≤ plane w (s h) C := by
  rcases C.eq_empty_or_nonempty with rfl|l
  · simp [plane]
  by_contra! t
  let D := ∑ j ∈ C, (4 * s h + 4 * priceOf C j)
  obtain ⟨n,g⟩ := exists_nat_gt (max 0 (D / -plane w (s h) C))
  obtain ⟨q,r⟩ := max_lt_iff.mp g
  have e : 0 < n := by exact_mod_cast q
  have b := (div_lt_iff₀ (neg_pos.mpr t)).mp r
  unfold D at b
  linarith only [stack a k C l n e,b]

theorem flat_nn (a : 2 ≤ h) (k : w = h ∨ w = h+1) (A : Finset Site) :
    0 ≤ flat w (s h) A := sum_nonneg fun _ _ => minimum a k _

end Dipolar.LayerEnergy
