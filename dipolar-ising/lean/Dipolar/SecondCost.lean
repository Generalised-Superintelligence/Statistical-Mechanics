module

public import Dipolar.SecondStencils

/-!
# Every finite strip fits the energy budget
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (reversal)
open Dipolar.SecondScan Dipolar.SecondCounting
open Dipolar.SecondCompression (reduce embed)
open scoped Classical
open Dipolar.SecondReading Dipolar.SecondStencils
open Dipolar.SecondOrientation (price)
open Dipolar.SecondBudget (cheap)
open Dipolar.SecondLevels (encodes bounded positive)
namespace Dipolar.SecondCost

variable {n : Span} {w : ℕ} {l : ℤ} {y : Config} {f : ℤ → ℕ} {A : Finset Site}

def place (n : Span) (x l : ℤ) (p : ℕ × ℕ) : Site :=
  (x+p.1-1,l+embed n ((p.2:ℤ)-4))

theorem injection (n : Span) (x l : ℤ) : Function.Injective (place n x l) := by
  rintro ⟨i,j⟩ ⟨k,t⟩ e
  simp only [place,Prod.mk.injEq,sub_left_inj,add_right_inj,
    (SecondCompression.order n).injective.eq_iff] at e ⊢
  omega

theorem identify (m : Span) (w : ℕ) (f : ℤ → ℕ) (i : ℤ) (j : ℕ) :
    tile m w (hist w f i) (f i) j = fee (cell m w f i j) := by
  norm_num [tile,fee,prism,paired,cell,hist]

theorem value (p : w = 2 ∨ w = 3) (a : encodes n l f A)
    (v : reversal (phase w) y A) (x : ℤ) (i j : ℕ) (h : j < height (reduce n)+4) :
    price layout (shift (place n x l (i,j)) y) =
      (tile (reduce n) w (hist w f (x+i)) (f (x+i)) j : ℝ) := by
  rw [identify]
  exact local_value (σ:=run w (x+i)) (by unfold run;split <;> simp)
    (SecondReading.read p a v (x+i) h)

theorem charge_bound (p : w = 2 ∨ w = 3) (c : cheap w A)
    (u : positive n) (a : encodes n l f A) (x : ℤ) (r : ℕ) :
    ∑ i ∈ range r, charge (reduce n) w (hist w f (x+i)) (f (x+i)) ≤ limit w := by
  let J := range (height (reduce n)+4)
  have v := SecondBudget.realization w A
  have t := SecondBudget.coverage p c v layout (((range r) ×ˢ J).image (place n x l))
  rw [sum_image (injection .. |>.injOn),sum_product] at t
  have d : SecondWitness.budget w = (limit w : ℝ) := by
    rcases p with rfl|rfl <;> norm_num [SecondWitness.budget,limit]
  rw [d] at t
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans (le_of_eq ?_) t
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [count _ (SecondCompression.shrink n u).2,Nat.cast_sum]
  exact sum_congr rfl fun j hj => (value p a v x i j (mem_range.mp hj)).symm

end Dipolar.SecondCost
