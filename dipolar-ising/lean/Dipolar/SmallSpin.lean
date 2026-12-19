module

public import Dipolar.SmallPayment
public import Dipolar.SmallReading
public import Dipolar.SecondStencils

/-!
# Identifying the integer test with the translated spin penalty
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
namespace Dipolar.SmallSpin

variable {σ : ℝ} {x : Config} {g : Pixel} {h : ℕ}

def Reads (h : ℕ) (x : Config) (σ : ℝ) (g : Pixel) :=
  ∀ k j : ℕ, k ≤ 5 → j ≤ cap h → spin (-(k:ℤ),j) x = signed σ (g k j)

theorem rectangle_value (u : σ = 1 ∨ σ = -1) (d : Reads h x σ g) (k j : ℕ)
    (a : k ≤ 5) (b : j ≤ cap h) :
    MixedTile.tile k j x = (rectangle g k j:ℝ) := by
  have z := d 0 0 (by decide) (Nat.zero_le _)
  have r := d k 0 a (Nat.zero_le _)
  have s := d 0 j (by decide) b
  simp only [MixedTile.tile,MixedTile.field,spin_shift,zero_add,Prod.mk_add_mk,add_zero,
    Int.natCast_zero,neg_zero] at z r s ⊢
  rw [show (0:Site) = (0,0) by rfl,z,r,s,d k j a b,SecondStencils.mixed u]
  unfold rectangle
  ring

theorem line_value (u : σ = 1 ∨ σ = -1) (d : Reads h x σ g) (i : ℕ)
    (a : i+1 ≤ cap h) :
    line i x = 4 * (axis g i:ℝ) := by
  have t := SmallCompression.scale h
  have a₁ := d (i+1) 0 (by omega) (by omega)
  have a₂ := d i 0 (by omega) (by omega)
  have a₃ := d 0 0 (by omega) (by omega)
  have a₄ := d 0 1 (by omega) (by omega)
  have a₅ := d 0 (i+1) (by omega) (by omega)
  rw [SmallPrice.line,testing]
  rw [show LocalTriangle.test (-1) (0,1) (0,(i:ℤ)+1) x =
    LocalTriangle.test (-1) (0,1) (0,(i:ℤ)+1) (shift 0 x) by rw [shift_zero],testing]
  simp only [Prod.mk_add_mk,Nat.cast_add,Nat.cast_one,Nat.cast_zero,neg_zero,add_zero,
    add_neg_cancel,show (1:ℤ)+-(i+1:ℤ) = -(i:ℤ) by omega] at a₁ a₂ a₃ a₄ a₅ ⊢
  rw [show (0:Site) = (0,0) by rfl,a₁,a₂,a₃,a₄,a₅,SecondStencils.turn u,SecondStencils.turn u]
  simp only [axis,Nat.cast_add,mul_add]

theorem pair_value (u : σ = 1 ∨ σ = -1) (d : Reads h x σ g) (i : ℕ)
    (a : i+1 ≤ cap h) :
    pair i x = 2 * (triangles g i:ℝ) := by
  have t := SmallCompression.scale h
  have a₁ := d (i+1) 0 (by omega) (by omega)
  have a₂ := d i (i+1) (by omega) (by omega)
  have a₃ := d 0 1 (by omega) (by omega)
  have a₄ := d (i+1) (i+1) (by omega) (by omega)
  have a₅ := d i 0 (by omega) (by omega)
  have a₆ := d 0 i (by omega) (by omega)
  rw [SmallPrice.pair,testing,testing]
  simp only [Prod.mk_add_mk,Nat.cast_add,Nat.cast_one,Nat.cast_zero,neg_zero,add_zero,
    add_neg_cancel,neg_add_cancel,show (1:ℤ)+-(i+1:ℤ) = -(i:ℤ) by omega,
    show (-1:ℤ)+(i+1:ℤ) = i by omega] at a₁ a₂ a₃ a₄ a₅ a₆ ⊢
  rw [a₁,a₂,a₃,a₄,a₅,a₆,agree u,agree u]
  simp only [triangles,Nat.cast_add]
  ring

theorem local_value (p : 3 ≤ h) (q : h ≤ 5) (u : σ = 1 ∨ σ = -1) (d : Reads h x σ g) :
    price h x = (tile h g:ℝ) := by
  have t := SmallCompression.scale h
  have M := rectangle_value u d
  have L := line_value u d
  have P := pair_value u d
  rw [price,total,squares,L 1 (by omega),L 2 (by omega),L 3 (by omega),
    M 1 1 (by decide) (by omega),M 1 2 (by decide) (by omega),M 2 1 (by decide) (by omega),
    M 2 2 (by decide) (by omega),M 3 1 (by decide) (by omega),M 1 3 (by decide) (by omega),
    M 3 2 (by decide) (by omega),M 2 3 (by decide) (by omega)]
  interval_cases h
  · rw [P 3 (by decide)]
    norm_num [tile,bonus];ring
  · rw [P 4 (by decide)]
    norm_num [tile,bonus];ring
  norm_num [tile,bonus];ring

end Dipolar.SmallSpin
