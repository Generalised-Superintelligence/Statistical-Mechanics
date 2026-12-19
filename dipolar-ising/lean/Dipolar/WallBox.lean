module

public import Dipolar.BlockEnergy

/-!
# Placement of an alternating rectangle

A horizontal nearest-neighbour step can alternate only across
a wall. Such steps cannot occur consecutively for widths at least
two. This leaves a single column or a pair of boundary columns.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.PlaneEnergy Dipolar.Stationary
open Dipolar.StrongPlaquette Dipolar.RectangleFlip Dipolar.FiniteChange
open Dipolar.TiedBackground Dipolar.PatternTable Dipolar.WallProfile
open Dipolar.ReversalEnergy Dipolar.OpenHamiltonian Dipolar.Corners
open Dipolar.IntervalPairs (pairs overlap)
open Dipolar.RectangleSplit (side)
open Dipolar.CornerIntegral (corner)
open Dipolar.SpectralGap (sign)
open Dipolar.BlockDefect (patch)
open Dipolar.WallSeries (line)
open Dipolar.BlockEnergy (columns)
namespace Dipolar.WallBox

variable {w m n : ℕ} {p : Site}

theorem column (t : 0 < w) (i : Site) :
    neel i * spin i (phase w) = sign i.1 * run w i.1 := by
  obtain ⟨k,j⟩ := i
  rw [neel,TiedBackground.read t]
  simp only
  linear_combination sign k * run w k * sign_square j

theorem adjacent (t : 0 < w) (i : ℤ) :
    sign i * run w i = sign (i+1) * run w (i+1) ↔ right w i := by
  have z : sign i ≠ 0 := by
    intro e
    have h := SpectralGap.sign_norm i
    rw [e,norm_zero] at h
    norm_num at h
  rw [sign_add,SpectralGap.sign_one,mul_assoc,mul_right_inj' z,neg_one_mul,← end_step t]
  constructor <;> intro h <;> linarith

theorem shape (t : 2 ≤ w) (u : 0 < m) (v : 0 < n)
    (b : alternating (phase w) (boxAt p m n)) : m = 1 ∨ m = 2 ∧ right w p.1 := by
  by_cases l : m = 1
  · exact .inl l
  have q : 0 < w := by omega
  have a : p ∈ boxAt p m n := by simp only [boxAt,mem_product,mem_Ico]; omega
  have k : (p.1+1,p.2) ∈ boxAt p m n := by simp only [boxAt,mem_product,mem_Ico]; omega
  have j := b _ a _ k
  rw [column q,column q] at j
  have r := (adjacent q p.1).mp j
  refine Or.inr ⟨?_,r⟩
  by_contra d
  have e : (p.1+1+1,p.2) ∈ boxAt p m n := by simp only [boxAt,mem_product,mem_Ico]; omega
  have h := b _ k _ e
  rw [column q,column q] at h
  exact (WallProfile.next t r).2 ((adjacent q _).mp h)

theorem eligible (t : 0 < w) (r : right w p.1) : alternating (phase w) (patch p) := by
  have l (i : Site) (e : i ∈ patch p) :
      neel i * spin i (phase w) = sign p.1 * run w p.1 := by
    rw [column t]
    rw [BlockDefect.mem] at e
    rcases show i.1 = p.1 ∨ i.1 = p.1+1 by omega with v|v
    · rw [v]
    · rw [v,← (adjacent t p.1).mpr r]
  exact fun i u j v => (l i u).trans (l j v).symm

theorem one (w : ℕ) (J : ℝ) (k : ℤ) :
    columns w J k 1 = WallSeries.field w k J := by
  have e : Ico k (k+1) = ({k}:Finset ℤ) := by
    ext u
    simp only [mem_Ico,mem_singleton]
    omega
  simp only [columns,Nat.cast_one,e,sum_singleton]

theorem two (t : 2 ≤ w) (J : ℝ) {k : ℤ} (r : right w k) :
    columns w J k 2 = 2 * line w := by
  have e : Ico k (k+2) = ({k,k+1}:Finset ℤ) := by
    ext u
    simp only [mem_Ico,mem_insert,mem_singleton]
    omega
  rw [columns,Nat.cast_ofNat,e,sum_insert (by simp),sum_singleton,WallSeries.endpoint t (Or.inr r),
    WallSeries.endpoint t (WallProfile.next t r).1,two_mul]

end Dipolar.WallBox
