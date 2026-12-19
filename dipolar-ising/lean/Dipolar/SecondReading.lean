module

public import Dipolar.SecondCounting

/-!
# Exact decoding of every spin used in a local test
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
namespace Dipolar.SecondReading

def residue (w : ℕ) (i : ℤ) := (i % (w:ℤ)).toNat

def hist (w : ℕ) (f : ℤ → ℕ) (i : ℤ) : State :=
  ⟨residue w i,f (i-4),f (i-3),f (i-2),f (i-1)⟩

def signed (σ : ℝ) (c : Bool) := if c then σ else -σ

def cell (m : Span) (w : ℕ) (f : ℤ → ℕ) (i : ℤ) (j k s : ℕ) :=
  paint m w (residue w i) k (f (i-k)) (s+j)

variable {n : Span} {w k s j : ℕ} {l : ℤ} {y : Config} {f : ℤ → ℕ} {A : Finset Site}

theorem residue_lt (p : 0 < w) (i : ℤ) : residue w i < w := by
  have t := Int.emod_lt_of_pos i (show (0:ℤ) < w by omega)
  unfold residue
  omega

theorem next (p : w = 2 ∨ w = 3) (f : ℤ → ℕ) (i : ℤ) :
    slide w (hist w f i) (f i) = hist w f (i+1) := by
  simp only [slide,hist]
  congr 1 <;> first | congr 1; omega | rcases p with rfl|rfl <;> norm_num [residue] <;> omega

theorem relative (p : w = 2 ∨ w = 3) (i : ℤ) (hk : k ≤ 4) :
    run w (i-k) = signed (run w i) (SecondScan.sign w (residue w i) k) := by
  rcases p with rfl|rfl <;> interval_cases k <;>
    norm_num [run,signed,SecondScan.sign,residue] <;> split_ifs <;> norm_num <;> omega

theorem decode (p : w = 2 ∨ w = 3) (a : SecondLevels.encodes n l f A)
    (v : reversal (phase w) y A) (i : ℤ) (h : j < height (reduce n)+4)
    (hk : k ≤ 4) (hs : s ≤ 4) :
    spin (i-k,l+embed n ((j:ℤ)-4)+s) y =
      signed (run w i) (cell (reduce n) w f i j k s) := by
  unfold cell paint
  rw [SecondBits.ink_bit _ _ _ _ _ _ (by omega),pixel,
    show ((↑(s+j):ℤ)-4) = (j:ℤ)-4+s by omega]
  have g := SecondCompression.transport a (i-k) ((j:ℤ)-4) (s:=(s:ℤ)) (by omega) (by omega)
  have pos : 0 < w := by omega
  by_cases b : (i-k,l+embed n ((j:ℤ)-4)+s) ∈ A
  · rw [SecondWitness.opposite pos v b,g.mp b,relative p i hk]
    cases SecondScan.sign w (residue w i) k <;> simp [signed]
  rw [SecondWitness.same pos v b,show flag (reduce n) ((j:ℤ)-4+s) (f (i-k)) = false from
    Bool.eq_false_iff.mpr (mt g.mpr b),relative p i hk,Bool.xor_false]

theorem read (p : w = 2 ∨ w = 3) (a : SecondLevels.encodes n l f A)
    (v : reversal (phase w) y A) (i : ℤ) (h : j < height (reduce n)+4)
    (k s : ℕ) (hk : k ≤ 4) (hs : s ≤ 4) :
    spin (1-(k:ℤ),s) (shift (i-1,l+embed n ((j:ℤ)-4)) y) =
      signed (run w i) (cell (reduce n) w f i j k s) := by
  simp only [spin_shift,Prod.mk_add_mk]
  rw [show 1-(k:ℤ)+(i-1) = i-k by omega,add_comm (s:ℤ)]
  exact decode p a v i h hk hs

end Dipolar.SecondReading
