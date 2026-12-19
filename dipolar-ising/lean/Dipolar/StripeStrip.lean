module

public import Dipolar.StencilReading

/-!
# Rows of a finite change

A row records the spins reversed relative to the background.
The score separates into a symmetric three-row term and a
two-row term that vanishes for identical rows.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal)
open Dipolar.FirstBand (s)
open Dipolar.StripeStencil
open Dipolar.StencilReading (value agrees)
open scoped Classical
namespace Dipolar.StripeStrip

abbrev Mask := ℤ → Bool
def empty : Mask := fun _ => false
def cells (a : Mask) (i : ℤ) : Row := ⟨a (i-1),a i,a (i+1)⟩
def row (R : Finset Site) (j : ℤ) : Mask := fun i => decide ((i,j) ∈ R)

structure Window where
  lo : ℤ
  hi : ℤ
  phase : ℤ → ℕ
  bound : ∀ i, phase i < 3
  step : ∀ i, phase (i+1) = StripeStencil.next (phase i)

def fits (W : Window) (a : Mask) := ∀ i, a i = true → W.lo < i ∧ i < W.hi
def pattern (W : Window) (x : Config) := ∀ i j : ℤ,
  spin (i,j) x = spin (i,0) x ∧
  spin (i-1,j) x = value (spin (i,0) x) (W.phase i == 2) ∧
  spin (i+1,j) x = value (spin (i,0) x) (W.phase i == 1)

def inside (W : Window) (a b c : Mask) :=
  ∑ i ∈ Icc W.lo W.hi, centered (W.phase i) (cells a i) (cells b i) (cells c i)
def joint (W : Window) (a b : Mask) :=
  ∑ i ∈ Icc W.lo W.hi, seam (W.phase i) (cells a i) (cells b i)
def stepCost (W : Window) (a b c : Mask) := inside W a b c + joint W b c
def layer (W : Window) (f : ℤ → Mask) (j : ℤ) := stepCost W (f (j-1)) (f j) (f (j+1))

variable {W : Window} {x y : Config} {D R : Finset Site} {σ : ℝ}

theorem inner_rev (W : Window) (a b c : Mask) : inside W a b c = inside W c b a :=
  sum_congr rfl fun _ _ => symmetric ..
theorem joint_rev (W : Window) (a b : Mask) : joint W a b = joint W b a :=
  sum_congr rfl fun _ _ => seam_rev ..
@[simp] theorem identical (W : Window) (a : Mask) : joint W a a = 0 := by simp [joint,unchanged]

theorem step_sum (W : Window) (a b c : Mask) :
    stepCost W a b c = ∑ i ∈ Icc W.lo W.hi,
      score (W.phase i) (cells a i) (cells b i) (cells c i) := by
  simp only [stepCost,inside,joint,score,sum_add_distrib]

@[simp] theorem zero (W : Window) : stepCost W empty empty empty = 0 := by
  rw [step_sum]
  exact sum_eq_zero (fun _ _ => StripeStencil.empty _)

@[simp] theorem fits_empty (W : Window) : fits W empty := by simp [fits,empty]

theorem bit (f : reversal x y R) {i j : ℤ} {b : Bool} (e : spin (i,j) x = value σ b) :
    spin (i,j) y = value σ (b ^^ row R j i) := by
  by_cases t : (i,j) ∈ R
  · rw [ReversalEnergy.turn f t,e]
    cases b <;> simp [row,t,value]
  have k : y (i,j) = x (i,j) := not_ne_iff.mp (mt (f _).mp t)
  simp only [spin,k] at e ⊢
  simpa [row,t] using e

theorem match_row (v : pattern W x) (f : reversal x y R) (i j r : ℤ) :
    agrees (spin (i,0) x) (shift (i,j) y) r (read (W.phase i) (cells (row R (j+r)) i)) := by
  obtain ⟨a,b,c⟩ := v i (j+r)
  have m := bit f (b:=true) (σ:=spin (i,0) x) a
  simp only [StencilReading.agrees,spin_shift,Prod.mk_add_mk,zero_add,show -1+i=i-1 by omega,
    add_comm (1:ℤ) i,add_comm r j,StripeStencil.read,cells]
  exact ⟨bit f b,by simpa using m,bit f c⟩

theorem price (v : pattern W x) (f : reversal x y R) (i j : ℤ) :
    (score (W.phase i) (cells (row R (j-1)) i) (cells (row R j) i)
      (cells (row R (j+1)) i) : ℝ) = CenterScore.price (shift (i,j) y) := by
  have e := StencilReading.readout (DiscreteSpins.sign (i,0) x)
    (match_row v f i j (-1)) (match_row v f i j 0) (match_row v f i j 1)
  simpa only [score,StripeStencil.centered,seam,Nat.cast_add,add_zero,sub_eq_add_neg] using e

theorem estimate (v : pattern W x) (f : reversal x y R)
    (k : StripeLaw.optimal (s 1) 1 x) (g : Agrees D x y) (A : Finset ℤ) :
    (↑(∑ j ∈ A, layer W (row R) j) : ℝ) ≤ 800 * difference (s 1) D x y := by
  have h := CenterScore.cost k g (Icc W.lo W.hi ×ˢ A)
  rw [sum_product,sum_comm] at h
  simp only [layer,step_sum,Nat.cast_sum,price v f]
  exact h

end Dipolar.StripeStrip
