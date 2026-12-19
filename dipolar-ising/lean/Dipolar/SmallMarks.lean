module

public import Dipolar.SmallExchange
public import Dipolar.SecondJumps
public import Dipolar.Stencil3
public import Dipolar.Stencil4
public import Dipolar.Stencil5

/-!
# Reduction to at most three vertical intervals of constant rows
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.RunLength (E)
open Dipolar.OrdinaryTie (phase)
open Dipolar.RectangleFlip (reversal)
open Dipolar.RunEnergy (expense)
open Dipolar.SecondBudget (flip marks)
open Dipolar.StripeStrip (Mask row)
open Dipolar.Stencil (Data weights amounts)
open Dipolar.StencilBudget (earned)
open Dipolar.FiniteWeights
open Dipolar.EdgeIntervals (unit)
open Dipolar.SingleColumn (vertical)
open Dipolar.SmallScan (limit)
open scoped Classical
namespace Dipolar.SmallMarks

def grid (h : ℕ) : Data :=
  if h = 3 then Stencil3.grid3 else if h = 4 then Stencil4.grid4 else Stencil5.grid5

structure Candidate (h w : ℕ) (A : Finset Site) : Prop where
  lo : 3 ≤ h
  hi : h ≤ 5
  width : w = h ∨ w = h+1
  multi : ¬ vertical A
  cheap : expense w (s h) A ≤ E h (s h)

variable {h w : ℕ} {A B : Finset Site} {S : Finset ℤ} {y : Config}

theorem valid (p : 3 ≤ h) (q : h ≤ 5) :
    MixedWeights.Admissible h (weights (grid h)) (amounts (grid h)) ∧
      MixedBudget.Pays h (weights (grid h)) := by
  interval_cases h
  · exact ⟨StencilBudget.two data3 (A:=Stencil3.grid3) (by decide) (by decide +kernel)
      (by decide +kernel),Stencil3.spectral⟩
  · exact ⟨StencilBudget.two data4 (A:=Stencil4.grid4) (by decide) (by decide +kernel)
      (by decide +kernel),Stencil4.spectral⟩
  · exact ⟨StencilBudget.two data5 (A:=Stencil5.grid5) (by decide) (by decide +kernel)
      (by decide +kernel),Stencil5.spectral⟩

theorem identity (x : Config) (i : Site) :
    MixedTile.tile 1 1 (shift (i+Corners.east) x) =
      FilterMoments.defect (shift i x) / 4 := by
  rw [MixedTile.tile,MixedTile.field,FilterMoments.defect,Neighbours.D]
  simp only [spin_shift,zero_add,Int.natCast_one]
  rw [show ((-1,0):Site) + (i+Corners.east) = i by
        ext <;> simp [Corners.east],
      show ((0,1):Site) + (i+Corners.east) = Corners.east+Corners.north+i by
        rw [show ((0,1):Site) = Corners.north from rfl]; abel,
      show ((-1,0):Site)+(0,1)+(i+Corners.east) = Corners.north+i by
        ext <;> simp [Corners.east,Corners.north],
      add_comm i Corners.east]
  ring

theorem few (c : Candidate h w A) (v : reversal (phase w) y A) (d : marks y B) :
    B.card < (if h = 5 then 6 else 10) := by
  obtain ⟨a,u⟩ := valid c.lo c.hi
  have m := MixedEstimate.two_columns c.width c.multi a u v
    (B.image fun i => i+Corners.east) ∅
  rw [sum_empty,add_zero,sum_image (by intro i _ j _;simp)] at m
  have e : (B.card:ℝ) ≤ ∑ i ∈ B, MixedTile.tile 1 1 (shift (i+Corners.east) y) := by
    conv_lhs => rw [← mul_one (B.card:ℝ),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i p
    rw [identity]
    linarith only [OrdinaryWitness.unit _ (d i p)]
  have k := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((add_le_add_right (mul_le_mul_of_nonneg_left e a.sign.1) _).trans
    (m.trans c.cheap)) Stencil.positive.le) (SmallExchange.cutoff c.lo c.hi)
  rw [mul_add,StencilBudget.score_eq,← mul_assoc,show (unit:ℝ)*(weights (grid h)).ρ =
    ((grid h).corner:ℝ) by rw [weights];dsimp;field_simp [Stencil.positive.ne']] at k
  have r : earned (grid h) 2 + (grid h).corner * (if h = 5 then 6 else 10) ≥ SmallScan.limit h := by
    have i := c.lo
    have j := c.hi
    interval_cases h <;> decide +kernel
  by_contra! t
  have b := r.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (grid h).corner t) _)
  exact k.not_ge (by exact_mod_cast b)

theorem transitions (c : Candidate h w A)
    (d : ∀ j ∈ S, row A j ≠ row A (j+1)) :
    S.card ≤ (if h = 5 then 2 else 4) := by
  have v := SecondBudget.realization w A
  have p := c.lo
  have r := c.width
  obtain ⟨B,e,u,_⟩ := SecondJumps.accumulate (by omega) v d
  have y := few c v u
  split_ifs at * <;> omega

theorem interior (c : Candidate h w A) (n : A.Nonempty) :
    ∃ l r : ℤ, l ≤ r ∧ (∀ p ∈ A, l ≤ p.2 ∧ p.2 ≤ r) ∧
      ((Ico l r).filter (fun j => row A j ≠ row A (j+1))).card ≤ (if h = 5 then 0 else 2) := by
  obtain ⟨⟨i,l⟩,a,l₁⟩ := exists_min_image A Prod.snd n
  obtain ⟨⟨t,r⟩,b,g⟩ := exists_max_image A Prod.snd n
  change ∀ p ∈ A, l ≤ p.2 at l₁
  change ∀ p ∈ A, p.2 ≤ r at g
  have m : l ≤ r := l₁ _ b
  refine ⟨l,r,m,fun p e => ⟨l₁ _ e,g _ e⟩,?_⟩
  let J := (Ico l r).filter (fun j => row A j ≠ row A (j+1))
  have x : row A (l-1) ≠ row A (l-1+1) := by
    have u : (i,l-1) ∉ A := fun b => (show ¬ l ≤ l-1 by omega) (l₁ _ b)
    exact fun e => by simpa [row,u,a] using congrFun e i
  have y : row A r ≠ row A (r+1) := by
    have u : (t,r+1) ∉ A := fun b => (show ¬ r+1 ≤ r by omega) (g _ b)
    exact fun e => by simpa [row,b,u] using congrFun e t
  have z : (insert (l-1) (insert r J)).card ≤ (if h = 5 then 2 else 4) := by
    apply transitions c
    intro j v
    simp only [mem_insert] at v
    rcases v with rfl|rfl|u
    · exact x
    · exact y
    exact (mem_filter.mp u).2
  rw [card_insert_of_notMem (by simp [J];omega),card_insert_of_notMem (by simp [J])] at z
  change J.card ≤ (if h = 5 then 0 else 2)
  split_ifs at * <;> omega

end Dipolar.SmallMarks
