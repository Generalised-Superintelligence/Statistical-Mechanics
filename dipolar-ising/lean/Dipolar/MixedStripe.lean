module

public import Dipolar.MixedBudget
public import Dipolar.MixedAxis
public import Dipolar.SecondWitness

/-!
# Vertical spin differences and the exact row supports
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
namespace Dipolar.MixedStripe

def diff (y : Config) (i j : ℤ) (r : ℕ) :=
  (spin (i,j) y - spin (i,j+r) y)/2

def columns (A : Finset Site) := A.image Prod.fst
def heights (A : Finset Site) := A.image Prod.snd

def widen (A : Finset Site) (K : ℕ) :=
  ((columns A) ×ˢ range (K+1)).image (fun p => p.1+(p.2:ℤ))
def extend (A : Finset Site) (N : ℕ) :=
  ((heights A) ×ˢ range (N+1)).image (fun p => p.1-(p.2:ℤ))

variable {A : Finset Site} {y : Config} {w r K N : ℕ} {i j : ℤ}

theorem inc (a : i ∈ columns A) (b : r ≤ K) : i+(r:ℤ) ∈ widen A K :=
  mem_image.mpr ⟨(i,r),mem_product.mpr ⟨a,mem_range.mpr (by omega)⟩,rfl⟩

theorem covered (a : i ∈ columns A) (K : ℕ) : i ∈ widen A K := by
  simpa using inc a (Nat.zero_le K)

theorem below (a : (i,j) ∈ A) (b : r ≤ N) : j-(r:ℤ) ∈ extend A N :=
  mem_image.mpr ⟨(j,r),mem_product.mpr
    ⟨mem_image.mpr ⟨(i,j),a,rfl⟩,mem_range.mpr (by omega)⟩,rfl⟩

theorem square (y : Config) (i j : ℤ) (r : ℕ) :
    diff y i j r ^ 2 = (1 - spin (i,j) y * spin (i,j+r) y)/2 := by
  rw [diff,div_pow,sub_sq,pow_two,pow_two,spin_sq,spin_sq]
  ring

theorem unit (a : diff y i j r ≠ 0) : diff y i j r ^ 2 = 1 := by
  simp only [diff,spin] at a ⊢
  split_ifs at * <;> norm_num at *

theorem affected (p : 0 < w) (v : reversal (phase w) y A)
    (a : diff y i j r ≠ 0) : (i,j) ∈ A ∨ (i,j+r) ∈ A := by
  by_contra! b
  exact a (by rw [diff,SecondWitness.same p v b.1,SecondWitness.same p v b.2,sub_self,zero_div])

theorem member (p : 0 < w) (v : reversal (phase w) y A)
    (a : diff y i j r ≠ 0) : i ∈ columns A := by
  rcases affected p v a with h|h <;> exact mem_image.mpr ⟨_,h,rfl⟩

theorem rows (p : 0 < w) (v : reversal (phase w) y A) {s : ℕ}
    (b : r+s ≤ N) (a : diff y i (j+s) r ≠ 0) : j ∈ extend A N := by
  rcases affected p v a with h|h
  · simpa only [add_sub_cancel_right] using below h (by omega : s ≤ N)
  have c := below h b
  rwa [show j+(s:ℤ)+r-↑(r+s:ℕ) = j by omega] at c

def row (p : 0 < w) (v : reversal (phase w) y A) (r : ℕ) (j : ℤ) : Row where
  value i := diff y i j r
  sites := (columns A).filter (fun i => diff y i j r ≠ 0)
  on_sites _ a := unit (mem_filter.mp a).2
  off_sites i a := by
    by_contra k
    exact a (mem_filter.mpr ⟨member p v k,k⟩)

theorem tile_value (y : Config) (i j : ℤ) (k r : ℕ) :
    (diff y i j r - diff y (i-k) j r)^2 = tile k r (shift (i,j) y) := by
  simp only [tile,MixedTile.field,diff,spin_shift,zero_add,Prod.mk_add_mk,
    add_zero,add_comm (r:ℤ) j,add_comm (-(k:ℤ)) i,sub_eq_add_neg]
  ring

theorem jump (p : 0 < w) (v : reversal (phase w) y A) (r : ℕ) (j : ℤ) (b : K ≤ N) :
    (row p v r j).jump K = ∑ i ∈ widen A N, tile K r (shift (i,j) y) := by
  let g := row p v r j
  have e : g.sites ⊆ columns A := filter_subset _ _
  have s : g.sites ∪ g.move K ⊆ widen A N := by
    intro i h
    rcases mem_union.mp h with t|t
    · exact covered (e t) _
    have d := inc (e ((g.moved _ _).mp t)) b
    rwa [sub_add_cancel] at d
  change (∑ i ∈ g.sites ∪ g.move K, (g.value i-g.value (i-K))^2) = _
  rw [sum_subset s]
  · exact sum_congr rfl fun _ _ => tile_value _ _ _ _ _
  intro i _ a
  rw [mem_union,g.moved] at a
  rw [g.off_sites i (mt Or.inl a),g.off_sites _ (mt Or.inr a),sub_self]
  norm_num

end Dipolar.MixedStripe
