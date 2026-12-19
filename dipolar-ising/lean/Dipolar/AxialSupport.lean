module

public import Dipolar.OrdinaryWitness

/-!
# Exterior witnesses in the width-one stripe

Read the pattern horizontally, so its sign is the parity of
the second coordinate. The two exterior sites in the long
direction witness a mismatch. A leftmost changed site gives
a triangle in each orientation.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.SparseCorners
open Dipolar.Neighbours Dipolar.FilterMoments
open Dipolar.Corners (east north)
open Dipolar.LocalTriangle (test planar)
open Dipolar.FirstBand (s)
open scoped Classical
open Dipolar.SpectralGap (sign sign_neg sign_one)
open Dipolar.PlaneEnergy (sign_add sign_square)
open Dipolar.LimitStripe (base read)
open Dipolar.OrdinaryWitness
open Dipolar.LimitEnergy (spinCost)
open Dipolar.KernelBounds (kernel_pos kernel_sum)
namespace Dipolar.AxialSupport

theorem optimal : StripeLaw.optimal (s 1) 1 base := by
  refine ⟨1,LimitStripe.unit,.inl rfl,true,(UniformRun.first LimitStripe.unit,true),?_⟩
  funext i
  simp [base,Board.sample,Board.offset,Board.coord,StripeGeometry.sample]

theorem upper : spinCost < 19/10 := by
  have r := (kernel_sum true).sum_add_tsum_nat_add 1
  have t : 0 ≤ ∑' n : ℕ, Periodization.kernel true (↑(n+1:ℕ)+1) :=
    tsum_nonneg fun n => (kernel_pos true (n+1)).le
  rw [Finset.sum_range_one,Nat.cast_zero,zero_add] at r
  rw [LimitEnergy.spinCost,LimitEnergy.total]
  linarith only [r,t,LimitEnergy.first_bound,AxisCutoff.estimate,StaggeredSelection.vertical]

variable {D R : Finset Site} {y : Config} {i j r : ℤ}

theorem prev (j : ℤ) : sign (j-1) = -sign j := by
  rw [sub_eq_add_neg,sign_add,sign_neg,sign_one,mul_neg_one]

theorem next (j : ℤ) : sign (j+1) = -sign j := by rw [sign_add,sign_one,mul_neg_one]

theorem same (f : reversal base y R) (t : (i,j) ∉ R) : spin (i,j) y = sign j := by
  have k : y (i,j) = base (i,j) := not_ne_iff.mp (mt (f _).mp t)
  rw [← LimitStripe.read i j]
  simp only [spin,k]

theorem turned (f : reversal base y R) (t : (i,j) ∈ R) : spin (i,j) y = -sign j := by
  rw [ReversalEnergy.turn f t,LimitStripe.read]

theorem before (f : reversal base y R) (t : (i,j) ∈ R) (b : ∀ p ∈ R, i ≤ p.1) :
    1/2 ≤ mismatch (shift (i-1,j) y) := by
  have h (a l : ℤ) (s : a < i) : spin (a,l) y = sign l := by
    exact same f (fun p => (not_le.mpr s) (b (a,l) p))
  rw [mismatch_eq,sub_add_cancel,turned f t,h _ _ (by omega),h _ _ (by omega),
    h _ _ (by omega),h _ _ (by omega),next,prev,FirstSquare.parity]
  have e : sign j * ((-sign j + sign j + -sign j + -sign j)/4) = -(1/2) := by
    linear_combination (-1/2) * sign_square j
  rw [e]
  norm_num

theorem after (f : reversal base y R) (t : (i,j) ∈ R) (b : ∀ p ∈ R, p.1 ≤ i) :
    1/2 ≤ mismatch (shift (i+1,j) y) := by
  have h (a l : ℤ) (s : i < a) : spin (a,l) y = sign l := by
    exact same f (fun p => (not_le.mpr s) (b (a,l) p))
  rw [mismatch_eq,add_sub_cancel_right,turned f t,h _ _ (by omega),h _ _ (by omega),
    h _ _ (by omega),h _ _ (by omega),next,prev,FirstSquare.parity]
  have e : sign j * ((sign j + -sign j + -sign j + -sign j)/4) = -(1/2) := by
    linear_combination (-1/2) * sign_square j
  rw [e]
  norm_num

theorem external (f : reversal base y R) (p : R.Nonempty) :
    ∃ A : Finset Site, A.card = 2 ∧ ∀ a ∈ A, 1/2 ≤ mismatch (shift a y) := by
  obtain ⟨⟨i,j⟩,u,h⟩ := exists_min_image R Prod.fst p
  obtain ⟨⟨k,l⟩,v,q⟩ := exists_max_image R Prod.fst p
  have g : i ≤ k := h _ v
  refine ⟨{(i-1,j),(k+1,l)},by simp [show i-1 ≠ k+1 by omega],?_⟩
  intro a e
  simp only [mem_insert,mem_singleton] at e
  rcases e with rfl|rfl
  · exact before f u h
  exact after f v q

theorem marker (f : reversal base y R) (t : (i,j) ∈ R) (a : r = 1 ∨ r = -1)
    (u : (i-2,j-r) ∉ R) (v : (i-1,j+r) ∉ R) :
    4 ≤ triangle (shift (i-2,j-r) y) r := by
  apply triangle_eq
  · rw [show i-2+1 = i-1 by omega,show j-r+2*r = j+r by omega,same f v,same f u]
    rcases a with rfl|rfl <;> simp [next,prev,← sub_eq_add_neg]
  rw [sub_add_cancel,sub_add_cancel,turned f t,same f u]
  rcases a with rfl|rfl <;> simp [next,prev]

theorem entry (f : reversal base y R) (p : R.Nonempty) (a : r = 1 ∨ r = -1) :
    ∃ i, 4 ≤ triangle (shift i y) r := by
  obtain ⟨⟨i,j⟩,u,h⟩ := exists_min_image R Prod.fst p
  refine ⟨_,marker f u a ?_ ?_⟩
  · exact fun k => (not_le.mpr (by omega : i-2 < i)) (h _ k)
  exact fun k => (not_le.mpr (by omega : i-1 < i)) (h _ k)

end Dipolar.AxialSupport
