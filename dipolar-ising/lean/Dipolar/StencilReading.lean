module

public import Dipolar.CenterScore

/-!
# From the integer stencil to the spin observable

The score is unchanged by reversing every spin. Represent spin
values relative to a common sign to make the arithmetic local.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.Neighbours Dipolar.FilterMoments Dipolar.OrdinaryWitness
open Dipolar.LocalTriangle (test planar)
open Dipolar.FirstBand (s)
open scoped Classical
open Dipolar.StripeStencil
open MeasureTheory
open Dipolar.CenterScore (tri)
namespace Dipolar.StencilReading

def value (σ : ℝ) (b : Bool) := if b then σ else -σ

def agrees (σ : ℝ) (x : Config) (j : ℤ) (a : Row) :=
  spin (-1,j) x = value σ a.left ∧ spin (0,j) x = value σ a.mid ∧ spin (1,j) x = value σ a.right

variable {σ : ℝ}

theorem equal (t : σ = 1 ∨ σ = -1) (a b c : Bool) :
    4 * (same a b c:ℝ) = 1 + value σ a * value σ b + value σ a * value σ c + value σ b * value σ c := by
  rcases t with rfl|rfl <;> cases a <;> cases b <;> cases c <;> norm_num [same,value]

theorem corner (t : σ = 1 ∨ σ = -1) (a b c d : Bool) :
    4 * (bend a b c d:ℝ) = (value σ a - value σ b - value σ c + value σ d)^2 := by
  rcases t with rfl|rfl <;> cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bend,value]

set_option maxHeartbeats 1200000 in
theorem closest (t : σ = 1 ∨ σ = -1) (a b c d e : Bool) :
    (lost a b c d e:ℝ) = 2 * FirstSquare.parity (value σ a *
      ((value σ c + value σ b + value σ e + value σ d)/4)) := by
  rcases t with rfl|rfl <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    norm_num [lost,value,FirstSquare.parity]

variable {x : Config} {a b c : Row}

theorem square (t : σ = 1 ∨ σ = -1) (j : agrees σ x 0 b) (l : agrees σ x 1 c) :
    (side b c:ℝ) = 15 * (defect (shift (-1,0) x) + defect x) := by
  unfold side defect Neighbours.D
  simp only [shift_add,spin_shift,zero_add,Corners.east,Corners.north,Prod.mk_add_mk,
    show (0:Site) = (0,0) by rfl]
  norm_num [j.1,j.2.1,j.2.2,l.1,l.2.1,l.2.2]
  linarith only [corner t b.left b.mid c.left c.mid,corner t b.mid b.right c.mid c.right]

theorem center (t : σ = 1 ∨ σ = -1)
    (i : agrees σ x (-1) a) (j : agrees σ x 0 b) (l : agrees σ x 1 c) :
    (near a b c:ℝ) = 552 * mismatch x + 65/4 * (CenterScore.plus x + CenterScore.minus x) := by
  have e := mismatch_eq x 0 0
  norm_num [show ((0,0):Site) = 0 by rfl,shift_zero] at e
  unfold near CenterScore.plus CenterScore.minus tri
  rw [e]
  simp only [show (0:Site) = (0,0) by rfl,i.1,i.2.1,i.2.2,j.1,j.2.1,j.2.2,l.1,l.2.1,l.2.2,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [closest t b.mid b.left b.right a.mid c.mid,
    equal t a.left c.mid b.right,equal t a.right c.mid b.left,
    equal t c.left a.mid b.right,equal t c.right a.mid b.left]

theorem readout (t : σ = 1 ∨ σ = -1)
    (i : agrees σ x (-1) a) (j : agrees σ x 0 b) (l : agrees σ x 1 c) :
    (near a b c:ℝ) + side b c = CenterScore.price x := by
  rw [center t i j l,square t j l,CenterScore.price]

end Dipolar.StencilReading
