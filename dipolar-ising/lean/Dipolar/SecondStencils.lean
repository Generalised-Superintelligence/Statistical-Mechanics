module

public import Dipolar.SecondReading

/-!
# Spin tests and Boolean counts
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
open Dipolar.SecondReading
open Dipolar.LocalTriangle (test)
open Dipolar.SecondOrientation (Layout price triangles side mono)
open Dipolar.SecondPrice (Htest Vtest)
open Dipolar.FilterMoments (defect)
open Dipolar.Corners (east north)
namespace Dipolar.SecondStencils

def layout : Layout where
  horizontal := (-1,0)
  vertical := (1,0)
  origin a d e := (if d = 1 then 1-((a:ℤ)+2) else 1, if e = 1 then 0 else (a:ℤ)+2)

def triple (t a b c : ℝ) := 1+t*(a*b)+a*c+t*(b*c)

variable {σ : ℝ}

theorem turn (h : σ = 1 ∨ σ = -1) (a b c : Bool) :
    triple (-1) (signed σ a) (signed σ b) (signed σ c) = 4 * (isolated a b c : ℝ) := by
  rcases h with rfl|rfl <;> cases a <;> cases b <;> cases c <;> norm_num [signed,triple,isolated]

theorem agree (h : σ = 1 ∨ σ = -1) (a b c : Bool) :
    triple 1 (signed σ a) (signed σ b) (signed σ c) = 4 * (same a b c : ℝ) := by
  rcases h with rfl|rfl <;> cases a <;> cases b <;> cases c <;> norm_num [signed,triple,same]

theorem mixed (h : σ = 1 ∨ σ = -1) (a b c d : Bool) :
    (signed σ a - signed σ b - signed σ c + signed σ d)^2 = 4 * (gap a b c d : ℝ) := by
  rcases h with rfl|rfl <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [signed,gap]

theorem testing (t : ℝ) (a b c : Site) (x : Config) :
    test t b c (shift a x) = triple t (spin a x) (spin (b+a) x) (spin (c+a) x) := by
  simp only [test,triple,spin_shift,zero_add]

def reads (x : Config) (σ : ℝ) (c : ℕ → ℕ → Bool) :=
  ∀ k s : ℕ, k ≤ 4 → s ≤ 4 → spin (1-(k:ℤ),s) x = signed σ (c k s)

variable {x : Config} {c : ℕ → ℕ → Bool}

theorem square_value (h : σ = 1 ∨ σ = -1) (b : reads x σ c) :
    defect x = 4 * (gap (c 1 0) (c 0 0) (c 1 1) (c 0 1) : ℝ) := by
  have b10 := b 1 0 (by decide) (by decide)
  have b00 := b 0 0 (by decide) (by decide)
  have b11 := b 1 1 (by decide) (by decide)
  have b01 := b 0 1 (by decide) (by decide)
  norm_num [defect,Neighbours.D,spin_shift,east,north,Prod.mk_add_mk] at b10 b00 b11 b01 ⊢
  rw [show (0:Site) = (0,0) by rfl,b10,b00,b11,b01,mixed h]

theorem axial (h : σ = 1 ∨ σ = -1) (b : reads x σ c) :
    SecondOrientation.isolated layout x = 4 *
      ((isolated (c 2 0) (c 1 0) (c 0 0) + isolated (c 0 0) (c 0 1) (c 0 2) : ℕ) : ℝ) := by
  have b20 := b 2 0 (by decide) (by decide)
  have b10 := b 1 0 (by decide) (by decide)
  have b00 := b 0 0 (by decide) (by decide)
  have b01 := b 0 1 (by decide) (by decide)
  have b02 := b 0 2 (by decide) (by decide)
  norm_num [SecondOrientation.isolated,layout,Htest,Vtest,testing,Prod.mk_add_mk]
    at b20 b10 b00 b01 b02 ⊢
  rw [b20,b10,b00,b01,b02,turn h,turn h,mul_add]

def paired (c : ℕ → ℕ → Bool) (a : ℕ) :=
  both (c (a+2) 0) (c 2 (a+2)) (c 0 a) (c (a+2) (a+2)) (c 2 0) (c 0 2) +
    both (c 0 0) (c a (a+2)) (c (a+2) a) (c 0 (a+2)) (c a 0) (c (a+2) 2)

theorem oblique (h : σ = 1 ∨ σ = -1) (b : reads x σ c) {a : ℕ} (g : a = 1 ∨ a = 2) :
    side layout a 1 x + side layout a (-1) x = 4 * (paired c a : ℝ) := by
  have b1  := b (a+2) 0 (by omega) (by decide)
  have b2  := b 2 (a+2) (by decide) (by omega)
  have b3  := b 0 a (by decide) (by omega)
  have b4  := b (a+2) (a+2) (by omega) (by omega)
  have b5  := b 2 0 (by decide) (by decide)
  have b6  := b 0 2 (by decide) (by decide)
  have b7  := b 0 0 (by decide) (by decide)
  have b8  := b a (a+2) (by omega) (by omega)
  have b9  := b (a+2) a (by omega) (by omega)
  have b10 := b 0 (a+2) (by decide) (by omega)
  have b11 := b a 0 (by omega) (by decide)
  have b12 := b (a+2) 2 (by omega) (by decide)
  rcases g with rfl|rfl <;>
    norm_num [side,mono,layout,testing,Prod.mk_add_mk,paired,both]
      at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 ⊢ <;>
    simp only [b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,agree h] <;> ring

def fee (c : ℕ → ℕ → Bool) :=
  225*gap (c 1 0) (c 0 0) (c 1 1) (c 0 1) +
    390*(isolated (c 2 0) (c 1 0) (c 0 0) + isolated (c 0 0) (c 0 1) (c 0 2)) +
    44*paired c 1 + 15*paired c 2

theorem local_value (h : σ = 1 ∨ σ = -1) (b : reads x σ c) : price layout x = (fee c : ℝ) := by
  have u := oblique h b (a:=1) (.inl rfl)
  have v := oblique h b (a:=2) (.inr rfl)
  unfold price triangles fee
  rw [square_value h b,axial h b]
  push_cast
  linarith only [u,v]

end Dipolar.SecondStencils
