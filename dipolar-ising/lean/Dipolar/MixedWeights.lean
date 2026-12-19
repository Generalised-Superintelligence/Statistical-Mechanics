module

public import Dipolar.MixedHeights

/-!
# Using a single row estimate at all vertical distances
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase)
open Dipolar.RectangleFlip (reversal)
open Dipolar.MixedBudget (Weights valid Pays signal)
open Dipolar.LocalTriangle (localCost test axial)
open scoped Classical
open Dipolar.MixedAxis (reserve turn fee)
open Dipolar.MixedTile (tile)
open Thermal.Mixed (Row)
open Dipolar.MixedStripe (diff row heights columns widen extend)
open Dipolar.MixedHeights (energy)
namespace Dipolar.MixedWeights

def mass (B : Weights) (r : ℕ) := ∑ k ∈ range B.K, B.c (k+1) r

structure Admissible (h : ℕ) (B : Weights) (W : ℕ → ℝ) : Prop where
  short : B.N < h
  sign : valid B
  pos : ∀ j ∈ range B.N, 0 ≤ W (j+1)
  one : ∀ j ∈ range B.N, W (j+1) ≤ 2 * mass B (j+1)
  cap : ∀ j ∈ range B.N, ∀ k ∈ range B.K, W (j+1) ≤ 2 * mass B (j+1) - B.c (k+1) (j+1)
  budget : ∀ j ∈ range B.N, (∑ r ∈ range B.N with j < r, W (r+1)) ≤ 2 * reserve h (j+1)

def charge (B : Weights) (r : ℕ) (y : Config) :=
  ∑ k ∈ range B.K, B.c (k+1) r * tile (k+1) r y

def score (B : Weights) (W : ℕ → ℝ) :=
  4 * ∑ j ∈ range B.N, (j+1:ℝ) * W (j+1)

def offsets (K : ℕ) := (range K).image (fun k => ((k+1:ℕ):ℤ))

variable {A : Finset Site} {y : Config} {B : Weights} {W : ℕ → ℝ}
  {h w j K : ℕ} {a b : ℤ}

theorem offset_sum (K : ℕ) (f : ℤ → ℝ) :
    ∑ i ∈ offsets K, f i = ∑ k ∈ range K, f (↑(k+1:ℕ)) := by
  rw [offsets,sum_image]
  exact fun i _ j _ e => by omega

theorem weight (u : Admissible h B W) (k : j ∈ range B.N) (g : Row) (d : a ≠ b) :
    W (j+1) * (g.value a ^ 2 + g.value b ^ 2) ≤
      ∑ i ∈ range B.K, B.c (i+1) (j+1) * g.jump (↑(i+1:ℕ)) := by
  let I := offsets B.K
  let c := fun i : ℤ => B.c i.toNat (j+1)
  have z : ∑ i ∈ I, c i = mass B (j+1) := by simp [I,c,offset_sum,mass]
  have q : ∀ i ∈ I, 0 < i := by
    intro i e
    obtain ⟨t,_,rfl⟩ := mem_image.mp e
    omega
  have v : ∀ i ∈ I, W (j+1) ≤ 2 * (∑ t ∈ I, c t) - c i := by
    intro i e
    obtain ⟨t,v,rfl⟩ := mem_image.mp e
    rw [z]
    simpa [c] using u.cap _ k t v
  have f := g.weighted a b d I q c (fun _ _ => u.sign.2 ..) _
    (by rw [z];exact u.one _ k) v
  simpa only [I,offset_sum,c,Int.toNat_natCast] using f

theorem stripe (u : Admissible h B W) (k : j ∈ range B.N) (d : a ≠ b)
    (p : 0 < w) (v : reversal (phase w) y A) (l : ℤ) :
    W (j+1) * (diff y a l (j+1)^2 + diff y b l (j+1)^2) ≤
      ∑ i ∈ widen A B.K, charge B (j+1) (shift (i,l) y) := by
  refine le_trans (weight u k (row p v (j+1) l) d) (le_of_eq ?_)
  unfold charge
  rw [sum_comm (s:=widen A B.K)]
  refine sum_congr rfl fun i e => ?_
  rw [MixedStripe.jump _ _ _ _ (mem_range.mp e),mul_sum]

theorem across (u : Admissible h B W) (d : a ≠ b) (p : 0 < w)
    (v : reversal (phase w) y A) (Y : Finset ℤ) (j : ℕ) (k : j ∈ range B.N) :
    W (j+1) * (energy y Y a j + energy y Y b j) ≤
      ∑ i ∈ widen A B.K, ∑ l ∈ Y, charge B (j+1) (shift (i,l) y) := by
  rw [energy,energy,← sum_add_distrib,mul_sum,sum_comm (s:=widen A B.K)]
  exact sum_le_sum fun l _ => stripe u k d p v l

end Dipolar.MixedWeights
