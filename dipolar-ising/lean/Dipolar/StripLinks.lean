module

public import Dipolar.FlipEnergy

/-!
# Signed interaction bounds from the first column

A color records agreement with the spin in the first column.
The integer contribution of each bond is rounded down, with
the direction of rounding reversed for opposite spins.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal)
open Dipolar.TiedBackground Dipolar.ReversalEnergy
open Dipolar.OpenHamiltonian Dipolar.StripShape
open scoped Classical
open Dipolar.StripeStrip
open Dipolar.StencilReading (value)
open Dipolar.FirstBand (s)
open Dipolar.ExactPowers (scale down)
namespace Dipolar.StripLinks

variable {x : Config} {W : Window}

def color (u : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (u == 1) == color (StripeStencil.next u) n

theorem chain (v : pattern W x) (i j : ℤ) (n : ℕ) :
    spin (i+n,j) x = value (spin (i,0) x) (color (W.phase i) n) := by
  induction n generalizing i with
  | zero => simpa [value,color] using (v i j).1
  | succ n ih =>
    rw [show i + ↑(n+1:ℕ) = i+1+n by omega, ih (i+1),(v i 0).2.2,W.step,color]
    cases (W.phase i == 1) <;> cases color (StripeStencil.next (W.phase i)) n <;> simp [value]

theorem read (v : pattern W x) (p : Site) {i : Site} (a : 0 ≤ i.1) :
    spin (p+i) x = value (spin (p.1,0) x) (color (W.phase p.1) i.1.toNat) := by
  have e := chain v p.1 (p.2+i.2) i.1.toNat
  rw [Int.toNat_of_nonneg a] at e
  exact e

def same (u : ℕ) (i j : Site) := color u i.1.toNat == color u j.1.toNat

theorem product (v : pattern W x) (p : Site) {i j : Site} (a : 0 ≤ i.1) (b : 0 ≤ j.1) :
    spin (p+i) x * spin (p+j) x = value 1 (same (W.phase p.1) i j) := by
  rw [read v p a,read v p b,same]
  cases color (W.phase p.1) i.1.toNat <;> cases color (W.phase p.1) j.1.toNat <;>
    simp [value,spin_sq]

def distance (p : Site) := p.1.natAbs^2 + p.2.natAbs^2

theorem radial (p : Site) : (distance p:ℝ) = radiusSq p := by
  simp [distance,radiusSq,sq_abs]

def est (b : Bool) (m : ℕ) : ℤ :=
  if m = 1 then (if b then -270000000 else -1000000000)
  else if b then down m else -((down m:ℤ)+1)

theorem lower (b : Bool) (p : Site) :
    (est b (distance p) : ℝ) ≤ scale * (coupling (s 1) p * value 1 b) := by
  have h := ExactPowers.enclosure (distance p)
  rw [ExactPowers.power,radial] at h
  have e : distance p = 1 ↔ radiusSq p = 1 := by rw [← radial]; norm_cast
  simp only [est,coupling,exchange,nearest,e]
  by_cases t : radiusSq p = 1
  · have a : 0 < s 1 := by
      rw [FirstBand.first]
      linarith only [FirstSquare.curvature,FirstSquare.combination]
    cases b <;> norm_num [t,interaction,value,scale] <;> linarith only [a,StripConstants.exchange]
  cases b <;> simp [t,value,interaction] <;> linarith only [h.1,h.2]

def price (u : ℕ) (i j : Site) := est (same u i j) (distance (j-i))

theorem bound (v : pattern W x) (p : Site) {i j : Site} (a : 0 ≤ i.1) (b : 0 ≤ j.1) :
    (price (W.phase p.1) i j:ℝ) ≤ scale * FlipEnergy.link x (s 1) (p+i) (p+j) := by
  rw [FlipEnergy.link,add_sub_add_left_eq_sub,product v p a b]
  exact lower _ _

end Dipolar.StripLinks
