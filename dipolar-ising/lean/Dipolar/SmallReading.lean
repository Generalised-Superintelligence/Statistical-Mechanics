module

public import Dipolar.SmallCompression
public import Dipolar.SmallCounting
public import Dipolar.SecondReading

/-!
# Exact decoding of compressed six-column windows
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
namespace Dipolar.SmallReading

def hist (w : ℕ) (f : ℤ → ℕ) (i : ℤ) : State :=
  ⟨residue w i,f (i-5),f (i-4),f (i-3),f (i-2),f (i-1)⟩

variable {H w k s j : ℕ} {n : Span} {l : ℤ} {y : Config} {f : ℤ → ℕ} {A : Finset Site}

set_option maxHeartbeats 1000000

theorem next (p : 3 ≤ w ∧ w ≤ 6) (f : ℤ → ℕ) (i : ℤ) :
    slide w (hist w f i) (f i) = hist w f (i+1) := by
  obtain ⟨p₁,p₂⟩ := p
  simp only [slide,hist]
  congr 1 <;> first | congr 1; omega | interval_cases w <;> norm_num [residue] <;> omega

theorem relative (p : 3 ≤ w ∧ w ≤ 6) (i : ℤ) (hk : k ≤ 5) :
    run w (i-k) = signed (run w i) (SecondScan.sign w (residue w i) k) := by
  obtain ⟨p₁,p₂⟩ := p
  interval_cases w <;> interval_cases k <;>
    norm_num [run,signed,SecondScan.sign,residue] <;> split_ifs <;> norm_num <;> omega

theorem decode (p : 3 ≤ w ∧ w ≤ 6) (a : SecondLevels.encodes n l f A)
    (v : reversal (phase w) y A) (i : ℤ) (h : j < height (reduce H n)+5)
    (hk : k ≤ 5) (hs : s ≤ cap H) :
    spin (i-k,l+embed H n ((j:ℤ)-5)+s) y =
      signed (run w i) (paint (reduce H n) w (hist w f i) (f i) j k s) := by
  have t := SmallCompression.scale H
  have e : SmallCounting.get (hist w f i) (f i) k = f (i-k) := by
    interval_cases k <;> norm_num [SmallCounting.get,hist]
  unfold paint
  rw [e]
  change _ = signed _ ((ink _ _ (residue w i) k _).testBit _)
  rw [SmallBits.ink_bit _ _ _ _ _ _ (by omega),SmallBits.pixel,
    show ((↑(s+j):ℤ)-5) = (j:ℤ)-5+s by omega]
  have g := SmallCompression.transport H a (i-k) ((j:ℤ)-5) (s:=(s:ℤ)) (by omega) (by omega)
  have pos : 0 < w := by omega
  by_cases b : (i-k,l+embed H n ((j:ℤ)-5)+s) ∈ A
  · rw [SecondWitness.opposite pos v b,g.mp b,relative p i hk]
    cases SecondScan.sign w (residue w i) k <;> simp [signed]
  rw [SecondWitness.same pos v b,show flag (reduce H n) ((j:ℤ)-5+s) (f (i-k)) = false from
    Bool.eq_false_iff.mpr (mt g.mpr b),relative p i hk,Bool.xor_false]

theorem read (p : 3 ≤ w ∧ w ≤ 6) (a : SecondLevels.encodes n l f A)
    (v : reversal (phase w) y A) (i : ℤ) (h : j < height (reduce H n)+5)
    (k s : ℕ) (hk : k ≤ 5) (hs : s ≤ cap H) :
    spin (-(k:ℤ),s) (shift (i,l+embed H n ((j:ℤ)-5)) y) =
      signed (run w i) (paint (reduce H n) w (hist w f i) (f i) j k s) := by
  simp only [spin_shift,Prod.mk_add_mk]
  rw [show -(k:ℤ)+i = i-k by omega,add_comm (s:ℤ)]
  exact decode p a v i h hk hs

end Dipolar.SmallReading
