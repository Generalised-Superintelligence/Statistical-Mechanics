module

public import Dipolar.SecondTail

/-!
# Two vertically separated columns lie above the wider cutoff
-/

@[expose] public section
open Dipolar.SecondLevels (Span flag height bit)
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.OrdinaryTie (phase)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (boxAt)
open Dipolar.FirstBand (s)
open Dipolar.OpenHamiltonian (coupling exchange nearest)
open Dipolar.FlipEnergy (link)
open Dipolar.RunEnergy (expense U)
open Dipolar.SecondShapes (slab narrow wide)
open scoped Classical
namespace Dipolar.SecondOrdered

theorem forward (a b : ℤ) (n : ℕ) (f : Site → ℝ) :
    ∑ i ∈ boxAt (a,b) 1 n, f i = ∑ k ∈ range n, f (a,b+k) := by
  symm
  refine sum_bij (fun k _ => (a,b+k)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k h
    rw [RunEnergy.mem]
    simp only [mem_range] at h
    dsimp only; omega
  · intro k _ i _ h
    simp only [Prod.mk.injEq] at h
    omega
  · intro i h
    rw [RunEnergy.mem] at h
    exact ⟨(i.2-b).toNat,mem_range.mpr (by dsimp only at h;omega),
      Prod.ext h.1.symm (by dsimp only at h ⊢;omega)⟩

theorem backward (a b : ℤ) (n : ℕ) (f : Site → ℝ) :
    ∑ i ∈ boxAt (a,b) 1 n, f i = ∑ k ∈ range n, f (a,b+n-1-k) := by
  symm
  refine sum_bij (fun k _ => (a,b+n-1-k)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k h
    rw [RunEnergy.mem]
    simp only [mem_range] at h
    dsimp only; omega
  · intro k _ i _ h
    simp only [Prod.mk.injEq] at h
    omega
  · intro i h
    rw [RunEnergy.mem] at h
    exact ⟨(b+n-1-i.2).toNat,mem_range.mpr (by dsimp only at h;omega),
      Prod.ext h.1.symm (by dsimp only at h ⊢;omega)⟩

variable {a b y z : ℤ} {r t : ℕ}

theorem cross (p : a ≠ b) (h : y+r ≤ z) (t : ℕ) (x : Config) (J : ℝ) :
    -(111/100) ≤ ∑ i ∈ boxAt (a,y) 1 r, ∑ j ∈ boxAt (b,z) 1 t, link x J i j := by
  rw [backward]
  have e := neg_le_neg (SecondTail.mass r t)
  simp only [← sum_neg_distrib] at e
  refine e.trans (sum_le_sum fun i _ => ?_)
  rw [forward]
  refine sum_le_sum fun j _ => SecondTail.tail p ?_ x J
  dsimp only;omega

theorem separate (p : a ≠ b) (y z : ℤ) (r t : ℕ) :
    Disjoint (boxAt (a,y) 1 r) (boxAt (b,z) 1 t) := by
  rw [disjoint_left]
  exact fun _ h k => p (((RunEnergy.mem.mp h).1).symm.trans (RunEnergy.mem.mp k).1)

theorem ordered (p : a ≠ b) (h : y+r ≤ z) (u : 0 < r) (v : 0 < t) :
    455/100 < expense 3 (s 2) (boxAt (a,y) 1 r ∪ boxAt (b,z) 1 t) := by
  have k := (SingleColumn.run RunSeparation.three (a,y) u).1
  have l := (SingleColumn.run RunSeparation.three (b,z) v).1
  rw [RunEnergy.union (separate p ..)]
  linarith only [k,l,EdgeTwo.pair_three,cross p h t (phase 3) (s 2)]

theorem wide_cost {A : Finset Site} (d : wide A) : 455/100 < expense 3 (s 2) A := by
  obtain ⟨x,y,z,r,t,u,v,h,rfl⟩ := d
  rcases h with h|h
  · exact ordered (by omega) h u v
  rw [union_comm]
  exact ordered (by omega) h v u

end Dipolar.SecondOrdered
