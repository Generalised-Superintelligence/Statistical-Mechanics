module

public import Dipolar.LayerCrossing
public import Dipolar.MixedMany

/-!
# Excluding all thin excitations without a bound on their height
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
open Dipolar.LayerPrice (H worst)
namespace Dipolar.LayerNarrow

variable {h w k : ℕ} {A : Finset Site}

theorem pair {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    4 / (x+y) ≤ 1/x + 1/y := by field_simp;nlinarith [sq_nonneg (x-y)]

theorem segment {a b : ℕ} (p : 0 < a) (l : a ≤ b) :
    2 * ((b:ℝ)-a) / (a+b:ℝ) ≤ H (b-1) - H (a-1) := by
  let f := fun i : ℕ => 1/((a:ℝ)+i)
  have t : H (b-1) = H (a-1) + ∑ i ∈ range (b-a), f i := by
    unfold H
    conv => lhs;rw [show b-1 = a-1+(b-a) by omega,sum_range_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [Nat.cast_add,Nat.cast_sub p,Nat.cast_one]
    ring_nf
  have z (i : ℕ) (e : i ∈ range (b-a)) :
      4 / (a+b:ℝ) ≤ f i + f (b-a-1-i) := by
    have u := mem_range.mp e
    have q : (a:ℝ) + i + ((a:ℝ) + ↑(b-a-1-i:ℕ)) ≤ (a:ℝ)+b := by
      exact_mod_cast (by omega : a+i+(a+(b-a-1-i)) ≤ a+b)
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) q).trans
      (pair (by positivity) (by positivity))
  have s := sum_le_sum (s:=range (b-a)) z
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_sub l,sum_add_distrib,sum_range_reflect] at s
  rw [t,add_sub_cancel_left]
  simp only [div_eq_mul_inv] at s ⊢
  linarith only [s]

theorem enlarge (p : 0 < k) (l : 6*k ≤ h+1) : 26/15 ≤ H h - H (k-1) := by
  have f := segment p (show k ≤ 2*k by omega)
  have g := segment (show 0 < 2*k by omega) (show 2*k ≤ 4*k by omega)
  have j := segment (show 0 < 4*k by omega) (show 4*k ≤ 6*k by omega)
  push_cast at f g j
  have z : (0:ℝ) < k := by exact_mod_cast p
  rw [show 2*(2*(k:ℝ)-k)/(k+2*k) = 2/3 by field_simp;ring] at f
  rw [show 2*(4*(k:ℝ)-2*k)/(2*k+4*k) = 2/3 by field_simp;ring] at g
  rw [show 2*(6*(k:ℝ)-4*k)/(4*k+6*k) = 2/5 by field_simp;ring] at j
  linarith only [f,g,j,LayerPrice.mono (by omega : 6*k-1 ≤ h)]

theorem small (p : 2 ≤ k) (a : k ≤ 4) (l : 20 ≤ h) :
    worst k ≤ s h ∧ 4 * s h - 4 < 4 * (s h - worst k) * k := by
  have b : 542/100 < s h := by
    have u : 3597/1000 < H 20 := by norm_num [H,sum_range_succ]
    linarith only [LayerCrossing.lower l,LayerPrice.mono l,u]
  interval_cases k <;> norm_num [worst,H,sum_range_succ] <;> constructor <;> linarith only [b]

theorem size (p : 5 ≤ k) : worst k ≤ (k:ℝ) := by
  induction k, p using Nat.le_induction with
  | base => norm_num [worst,H,sum_range_succ]
  | succ k p ih =>
    have f : H k = H (k-1) + 1/(k:ℝ) := by
      have q := LayerPrice.succ (k-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one,sub_add_cancel] at q
      exact q
    rw [worst,Nat.add_sub_cancel,Nat.cast_succ,f]
    unfold worst at ih
    have e : 2 ≤ (k:ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    linarith only [ih,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) e]

theorem comparison (p : 2 ≤ k) (l : 6*k ≤ h+1) (a : 20 ≤ h) :
    worst k ≤ s h ∧ 4 * s h - 4 < 4 * (s h - worst k) * k := by
  by_cases t : k ≤ 4
  · exact small p t a
  have b : 1 < s h - worst k := by
    unfold worst
    linarith only [LayerCrossing.lower a,enlarge (by omega) l]
  refine ⟨by linarith only [b],?_⟩
  have e : 1 < (k:ℝ) := by exact_mod_cast p
  nlinarith only [mul_pos (sub_pos.mpr e) (sub_pos.mpr b),size (by omega : 5 ≤ k)]

theorem thin (a : 20 ≤ h) (g : w = h ∨ w = h+1) (p : 2 ≤ (columns A).card)
    (l : 6 * (columns A).card ≤ h+1) : E h (s h) < expense w (s h) A := by
  obtain ⟨u,v⟩ := comparison p l a
  refine lt_of_lt_of_le ?_ (LayerPrice.apply_bound (by omega) g u (fun _ e => LayerPrice.basic e p))
  exact lt_trans (RunSeparation.ceiling (by omega) _) (by linarith only [v])

theorem criterion (a : 20 ≤ h) {Q : ℕ} (q : 0 < Q) (l : 6 * (Q-1) ≤ h+1)
    {B : MixedBudget.Weights} {W : ℕ → ℝ} (g : MixedMany.Scheme h Q B W)
    (b : MixedBudget.Pays h B) (u : 8 * H h - 387/100 ≤ MixedMany.total Q B W) :
    ColumnCriterion.Test h := by
  have f (w : ℕ) (e : w = h ∨ w = h+1) :
      RunCatalog.Cut w (s h) (ColumnCriterion.Cutoff h w) := by
    intro A _ v
    rw [ColumnCriterion.Cutoff,ite_eq_right (by omega : h ≠ 2)] at v
    by_contra t
    obtain ⟨i,r,j,y,d⟩ := MixedEstimate.occupied t
    have p : 2 ≤ (columns A).card := by
      have k := card_le_card (show {i,j} ⊆ columns A from insert_subset r (singleton_subset_iff.mpr y))
      rwa [card_pair d] at k
    by_cases x : Q ≤ (columns A).card
    · have k := (MixedMany.bound e q x g b).trans v
      linarith only [k,u,LayerCrossing.upper (by omega : 1 ≤ h),
        RunSeparation.ceiling (by omega : 3 ≤ h) (s h)]
    exact (thin a e p (by omega)).not_ge v
  exact ⟨f _ (.inl rfl),f _ (.inr rfl)⟩

end Dipolar.LayerNarrow
