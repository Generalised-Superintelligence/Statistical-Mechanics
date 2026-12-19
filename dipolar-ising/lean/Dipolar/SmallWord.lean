module

public import Dipolar.SmallRange
public import Dipolar.SmallCost
public import Dipolar.SecondBars

/-!
# Completeness of the search for changes of arbitrary horizontal diameter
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
open Dipolar.SecondWord (word ends)
namespace Dipolar.SmallWord

variable {n : Span} {w h : ℕ} {l x : ℤ} {f : ℤ → ℕ} {A : Finset Site}

theorem total (p : 3 ≤ w ∧ w ≤ 6) (m : Span) (f : ℤ → ℕ) (x : ℤ) (r : ℕ) :
    cost m h w (hist w f x) (word f x r) =
      ∑ i ∈ range r, charge m h w (hist w f (x+i)) (f (x+i)) := by
  induction r generalizing x with
  | zero => simp [word,cost]
  | succ r ih =>
    rw [word,cost,SmallReading.next p,ih,sum_range_succ']
    simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,← add_assoc,
      add_right_comm x (1:ℤ)]
    exact Nat.add_comm ..

theorem initial (w : ℕ) (d : ∀ i < x, f i = 0) : start (residue w x) = hist w f x := by
  simp only [hist,start,d _ (show x-1 < x by omega),d _ (show x-2 < x by omega),
    d _ (show x-3 < x by omega),d _ (show x-4 < x by omega),d _ (show x-5 < x by omega)]

theorem final (r : ℕ) (d : ∀ i > x+r, f i = 0) :
    word f x (r+1) ++ [0,0,0,0,0] = word f x (r+1+5) := by
  rw [SecondWord.append f x (r+1) 5]
  congr 1
  simp only [word]
  exact congrArg₂ List.cons (d _ (by omega)).symm (congrArg₂ List.cons (d _ (by omega)).symm
    (congrArg₂ List.cons (d _ (by omega)).symm (congrArg₂ List.cons (d _ (by omega)).symm
      (congrArg₂ List.cons (d _ (by omega)).symm rfl))))

theorem shape (c : Candidate h w A) (u : positive n) (b : bounded f)
    (z : h = 5 → n.b = 1 ∧ n.c = 1) (a : encodes n l f A) (r : ℕ)
    (hx : f x ≠ 0) (hy : f (x+r) ≠ 0) (L : ∀ i < x, f i = 0)
    (R : ∀ i > x+r, f i = 0) :
    allowed (reduce h n) w (residue w x) (word f x (r+1)) = true := by
  obtain ⟨m,q,k⟩ := SmallCompression.shrink h _ u z
  have p := c.lo
  have e := c.hi
  have v := c.width
  have t : bill (reduce h n) h w (start (residue w x)) (word f x (r+1)) ≤ limit h := by
    rw [bill,initial w L,final r R,total (by omega)]
    exact SmallCost.charge_bound c a q x _
  exact SmallSearch.classify m q (SmallRange.verified p e v m k)
    (residue_lt (by omega) x) hx (ends b r hy 0) t

theorem constant {r w z : ℕ} (a : word f x r = List.replicate w z) :
    r = w ∧ ∀ i : ℤ, x ≤ i → i < x+w → f i = z := by
  induction r generalizing w x with
  | zero =>
    cases w <;> simp [word,List.replicate_succ] at a
    exact ⟨rfl,by intros;omega⟩
  | succ r ih =>
    cases w with
    | zero => simp [word] at a
    | succ w =>
      rw [word,List.replicate_succ,List.cons.injEq] at a
      obtain ⟨e,d⟩ := ih a.2
      refine ⟨by omega,fun i v t => ?_⟩
      by_cases g : i = x
      · rw [g,a.1]
      exact d _ (by omega) (by omega)

end Dipolar.SmallWord
