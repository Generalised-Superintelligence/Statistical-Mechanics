module

public import Dipolar.OrdinaryPrice

/-!
# Counting witnesses to a local energy lower bound

Each test can be counted on a separate set. A site that witnesses
several different tests earns each of their contributions.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.SparseCorners
open Dipolar.Neighbours Dipolar.FilterMoments
open Dipolar.Corners (east north)
open Dipolar.LocalTriangle (test planar)
open Dipolar.FirstBand (s)
open scoped Classical
open Dipolar.OrdinaryPrice
namespace Dipolar.OrdinaryWitness

def triangle (x : Config) (r : ℤ) := test 1 (1,2*r) (2,r) x
def corner (x : Config) := Neighbours.D (spin 0) x

variable {D A B C E : Finset Site} {x y : Config}

theorem triangle_sum (x : Config) :
    planar 1 1 x = (triangle x 1 + triangle x (-1)) / 2 := by
  norm_num [triangle,planar]

theorem unit (x : Config) (e : corner x ≠ 0) : 4 ≤ defect x := by
  simp only [defect,corner,Neighbours.D,spin_shift,zero_add] at *
  unfold spin at *
  split_ifs at * <;> norm_num at *

theorem extend {f : Site → ℝ} {c : ℝ} (p : A ⊆ B) (g : ∀ i, 0 ≤ f i)
    (h : ∀ i ∈ A, c ≤ f i) : (A.card:ℝ)*c ≤ ∑ i ∈ B, f i := by
  have v := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at v
  exact v.trans (sum_le_sum_of_subset_of_nonneg p (fun i _ _ => g i))

theorem price_count (k : StripeLaw.optimal (s 1) 1 x) (t : Agrees D x y)
    (a : ∀ i ∈ A, 1/2 ≤ mismatch (shift i y))
    (b : ∀ i ∈ B, 4 ≤ triangle (shift i y) 1)
    (c : ∀ i ∈ C, 4 ≤ triangle (shift i y) (-1))
    (e : ∀ i ∈ E, corner (shift i y) ≠ 0) :
    276*(A.card:ℝ) + 130*((B.card:ℝ)+C.card) + 120*(E.card:ℝ) ≤
      800 * difference (s 1) D x y := by
  let L := (A ∪ B) ∪ (C ∪ E)
  have u := extend (show A ⊆ L by unfold L; grind) (fun i => nearest (shift i y)) a
  have v := extend (show B ⊆ L by unfold L; grind)
    (f := fun i => triangle (shift i y) 1) (fun _ => mono ..) b
  have w := extend (show C ⊆ L by unfold L; grind)
    (f := fun i => triangle (shift i y) (-1)) (fun _ => mono ..) c
  have z := extend (show E ⊆ L by unfold L; grind)
    (f := fun i => defect (shift i y)) (fun _ => sq_nonneg _) (fun i h => unit _ (e i h))
  have q := OrdinaryPrice.finite k t L
  simp only [price,triangle_sum,sum_add_distrib,← mul_sum,← sum_div] at q
  linarith only [u,v,w,z,q]

theorem corner_eq (x : Config) (i j : ℤ) :
    corner (shift (i,j) x) = SparseCorners.mixed (fun k l => spin (k,l) x) i j := by
  simp only [corner,Neighbours.D,shift_add,spin_shift,zero_add,SparseCorners.mixed,east,north,Prod.mk_add_mk]
  simp only [zero_add,add_comm (1:ℤ)]
  ring

theorem mismatch_eq (x : Config) (i j : ℤ) :
    mismatch (shift (i,j) x) = FirstSquare.parity (spin (i,j) x *
      ((spin (i+1,j) x + spin (i-1,j) x + spin (i,j+1) x + spin (i,j-1) x)/4)) := by
  simp only [mismatch,n,localQ,Q,shift_add,spin_shift,zero_add,east,north,Prod.mk_add_mk,
    Prod.neg_mk,neg_zero,sub_eq_add_neg,add_comm (1:ℤ),add_comm (-1:ℤ)]

theorem triangle_eq (x : Config) (i j r : ℤ)
    (a : spin (i+1,j+2*r) x = spin (i,j) x) (b : spin (i+2,j+r) x = spin (i,j) x) :
    4 ≤ triangle (shift (i,j) x) r := by
  simp only [triangle,test,spin_shift,zero_add,Prod.mk_add_mk,add_comm (1:ℤ),add_comm (2:ℤ),
    add_comm r j,add_comm (2*r) j,a,b,spin_sq]
  norm_num

end Dipolar.OrdinaryWitness
