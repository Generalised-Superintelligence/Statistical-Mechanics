module

public import Dipolar.SmallSpin

/-!
# Charging an arbitrary finite strip to its physical energy
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (reversal)
open Dipolar.SecondLevels (Span height flag encodes positive bounded)
open Dipolar.SecondReading (residue signed residue_lt)
open Dipolar.SmallScan Dipolar.SmallCounting
open Dipolar.SmallCompression (reduce embed)
open scoped Classical
open Dipolar.SecondStencils (turn agree mixed testing)
open Dipolar.SmallPrice (line pair squares total price)
open Dipolar.SmallMarks (Candidate)
open Dipolar.SmallReading (hist)
open Dipolar.SmallSpin (local_value)
namespace Dipolar.SmallCost

variable {n : Span} {h w : ℕ} {l : ℤ} {y : Config} {f : ℤ → ℕ} {A : Finset Site}

def place (h : ℕ) (n : Span) (x l : ℤ) (p : ℕ × ℕ) : Site :=
  (x+p.1,l+embed h n ((p.2:ℤ)-5))

theorem injection (h : ℕ) (n : Span) (x l : ℤ) : Function.Injective (place h n x l) := by
  rintro ⟨i,j⟩ ⟨k,t⟩ e
  simp only [place,Prod.mk.injEq,sub_left_inj,add_right_inj,
    (SmallCompression.order h n).injective.eq_iff] at e ⊢
  omega

theorem value (c : Candidate h w A) (a : encodes n l f A)
    (v : reversal (phase w) y A) (x : ℤ) (i j : ℕ) (t : j < height (reduce h n)+5) :
    price h (shift (place h n x l (i,j)) y) =
      (tile h (paint (reduce h n) w (hist w f (x+i)) (f (x+i)) j) : ℝ) := by
  have d := c.width
  have p := c.lo
  have q := c.hi
  exact local_value p q (σ:=run w (x+i)) (by unfold run;split <;> simp)
    (SmallReading.read (by omega) a v (x+i) t)

theorem charge_bound (c : Candidate h w A) (a : encodes n l f A)
    (q : SmallBits.short (reduce h n)) (x : ℤ) (r : ℕ) :
    ∑ i ∈ range r, charge (reduce h n) h w (hist w f (x+i)) (f (x+i)) ≤ limit h := by
  let J := range (height (reduce h n)+5)
  have v := SecondBudget.realization w A
  have t := SmallPayment.coverage c v (((range r) ×ˢ J).image (place h n x l))
  rw [sum_image (injection .. |>.injOn),sum_product] at t
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans (le_of_eq ?_) t
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [SmallCounting.count _ q,Nat.cast_sum]
  exact sum_congr rfl fun j hj => (value c a v x i j (mem_range.mp hj)).symm

end Dipolar.SmallCost
