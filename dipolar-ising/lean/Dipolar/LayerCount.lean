module

public import Dipolar.MixedEstimate

/-!
# Column overlaps and the number of vertical intervals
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
namespace Dipolar.LayerCount

def overlap (X Y : Finset ℤ) (r : ℤ) : ℝ := ((X.filter fun t => t+r ∈ Y).card:ℝ)
def gaps (Y : Finset ℤ) (r : ℤ) : ℝ := ((Y.filter fun t => t+r ∉ Y).card:ℝ)
def runs (Y : Finset ℤ) := gaps Y 1
def loss (X Y : Finset ℤ) (n : ℕ) :=
  2*overlap X Y 0 - overlap X Y n - overlap X Y (-(n:ℤ))

theorem formula (X Y : Finset ℤ) (r : ℤ) :
    overlap X Y r = ∑ t ∈ X, if t+r ∈ Y then (1:ℝ) else 0 := by
  rw [← sum_filter]
  simp [overlap]

theorem rev (X Y : Finset ℤ) (r : ℤ) : overlap X Y r = overlap Y X (-r) := by
  apply congrArg Nat.cast
  refine card_bij (fun t _ => t+r) ?_ ?_ ?_
  · intro t e
    obtain ⟨a,b⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨b,by simpa⟩
  · intro i _ j _ e
    exact add_right_cancel e
  intro t e
  obtain ⟨a,b⟩ := mem_filter.mp e
  exact ⟨t + -r,mem_filter.mpr ⟨b,by simpa⟩,by simp⟩

theorem sum (Y : Finset ℤ) (r : ℤ) : overlap Y Y r + gaps Y r = Y.card := by
  rw [overlap,gaps,← Nat.cast_add,card_filter_add_card_filter_not]

theorem even (Y : Finset ℤ) (r : ℤ) : gaps Y r = gaps Y (-r) := by
  linarith only [sum Y r,sum Y (-r),rev Y Y r]

theorem positive {Y : Finset ℤ} (h : Y.Nonempty) : 1 ≤ runs Y := by
  have e : Y.max' h + 1 ∉ Y := fun e => by have := le_max' _ _ e;omega
  have z : 1 ≤ (Y.filter fun t => t+1 ∉ Y).card :=
    card_pos.mpr ⟨Y.max' h,mem_filter.mpr ⟨max'_mem _ h,e⟩⟩
  unfold runs gaps
  exact_mod_cast z

theorem interval (n : ℕ) (p : 0 < n) : runs (Ico (0:ℤ) n) = 1 := by
  have e : (Ico (0:ℤ) n).filter (fun t => t+1 ∉ Ico (0:ℤ) n) = {(n:ℤ)-1} := by
    ext t;simp;omega
  rw [runs,gaps,e,card_singleton,Nat.cast_one]

theorem diff (X Y : Finset ℤ) (a b : ℤ) :
    overlap X Y a - overlap X Y b ≤ gaps Y (b-a) := by
  let A := X.filter fun t => t+a ∈ Y
  let B := X.filter fun t => t+b ∈ Y
  have u : (A \ B).card ≤ (Y.filter (fun x => x+(b-a) ∉ Y)).card := by
    refine card_le_card_of_injOn (fun t => t+a) ?_ (fun _ _ _ _ e => add_right_cancel e)
    intro t e
    obtain ⟨f,d⟩ := mem_sdiff.mp e
    obtain ⟨x,y⟩ := mem_filter.mp f
    have h : t + a + (b-a) = t + b := by ring
    exact mem_filter.mpr ⟨y, fun z => d (mem_filter.mpr ⟨x, by simpa only [h] using z⟩)⟩
  have d := card_sdiff_add_card_inter A B
  have v : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
  have t : A.card ≤ (Y.filter (fun x => x+(b-a) ∉ Y)).card + B.card := by omega
  rw [sub_le_iff_le_add,overlap,overlap,gaps]
  exact_mod_cast t

theorem step (X Y : Finset ℤ) (n : ℕ) :
    |overlap X Y 0 - overlap X Y n| ≤ n * runs Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := diff X Y (n:ℤ) (↑(n+1:ℕ))
    have f := diff X Y (↑(n+1:ℕ)) (n:ℤ)
    rw [show (↑(n+1:ℕ) : ℤ)-n=1 by omega] at e
    rw [show (n:ℤ)- ↑(n+1:ℕ) = -1 by omega,← even] at f
    have k : |overlap X Y n - overlap X Y (↑(n+1:ℕ))| ≤ runs Y :=
      abs_sub_le_iff.mpr ⟨e,f⟩
    apply le_trans (abs_sub_le _ (overlap X Y n) _)
    convert add_le_add ih k using 1
    push_cast;ring

theorem bound (X Y : Finset ℤ) (n : ℕ) : |loss X Y n| ≤ 2 * n * runs Y := by
  have k : |overlap X Y 0 - overlap X Y (-(n:ℤ))| ≤ n * runs Y := by
    have h : |overlap X Y 0 - overlap X Y (-(n:ℤ))| ≤ gaps Y n := by
      rw [abs_sub_le_iff]
      constructor
      · simpa only [sub_zero,← even] using diff X Y 0 (-(n:ℤ))
      simpa only [zero_sub,neg_neg] using diff X Y (-(n:ℤ)) 0
    apply le_trans h
    have r := step Y Y n
    rw [show overlap Y Y 0 = Y.card by simp [overlap],show (Y.card:ℝ) - overlap Y Y n =
      gaps Y n by linarith only [sum Y n]] at r
    exact (le_abs_self _).trans r
  rw [loss,show ∀ x a b : ℝ, 2*x-a-b = (x-a)+(x-b) by intros;ring]
  apply le_trans (abs_add_le ..)
  linarith only [step X Y n,k]

theorem self (Y : Finset ℤ) : loss Y Y 1 = 2 * runs Y := by
  rw [loss,Nat.cast_one,show overlap Y Y 0 = Y.card by simp [overlap],runs]
  linarith only [rev Y Y 1,sum Y 1]

end Dipolar.LayerCount
