module

public import Dipolar.StaggeredSelection
public import Dipolar.FilterSwap

/-!
# Dependence of a finite flip on the exchange

The slope is a multiple of four. Thus comparison with two
affine costs can sometimes be made using only the endpoints,
even if the two costs exchange order inside the interval.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.StrongPlaquette
open Dipolar.TiedBackground (phase)
open Dipolar.GibbsStability (exchange)
open scoped Classical
namespace Dipolar.FlipSlope

def slope (D : Finset Site) (x y : Config) := -(∑ a ∈ OpenHamiltonian.bonds, loss D x y a) / 2

variable {D : Finset Site} {x y : Config} {L J U : ℝ}

theorem affine (D : Finset Site) (x y : Config) (J L : ℝ) :
    difference J D x y = difference L D x y + (J-L) * slope D x y := by
  have e (t : ℝ) := FilterSwap.identity (singleton_nonempty (0:Site)) D x y t
  have u := e J
  have v := e L
  rw [FilterSwap.localExchange,← mul_sum] at u v
  rw [slope]
  linear_combination u/2 - v/2

theorem split (D : Finset Site) (x y : Config) (p : L ≤ J) (q : J ≤ U) (m : ℝ) :
    difference L D x y + (J-L) * m ≤ difference J D x y ∨
    difference U D x y + (J-U) * m ≤ difference J D x y := by
  rcases le_total m (slope D x y) with a|a
  · exact Or.inl ((add_le_add_right (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr p)) _).trans_eq
      (affine D x y J L).symm)
  · exact Or.inr ((add_le_add_right (mul_le_mul_of_nonpos_left a (sub_nonpos.mpr q)) _).trans_eq
      (affine D x y J U).symm)

theorem between (D : Finset Site) (x y : Config) (p : L ≤ J) (q : J ≤ U) :
    difference L D x y ≤ difference J D x y ∨ difference U D x y ≤ difference J D x y := by
  simpa using split D x y p q 0

theorem even_term (x y : Config) (i a : Site) : ∃ z : ℤ, term x y i a = 4*z := by
  unfold term spin
  split_ifs <;> first | (refine ⟨0,?_⟩; norm_num; done) |
    (refine ⟨1,?_⟩; norm_num; done) | (refine ⟨-1,?_⟩; norm_num)

theorem multiple (D : Finset Site) (x y : Config) (a : Site) : ∃ z : ℤ, loss D x y a = 4*z := by
  choose z e using fun i => even_term x y i a
  refine ⟨∑ i ∈ D, z i,?_⟩
  simp only [loss,e,Int.cast_sum,mul_sum]

theorem symmetry (u : Agrees D x y) (a : Site) : loss D x y (-a) = loss D x y a := by
  rw [FiniteChange.bonds u,FiniteChange.bonds u]
  apply sum_bij' (fun i _ => -a+i) (fun i _ => a+i)
  · intro i h
    simp only [affected,neg_neg,mem_union,mem_image] at h ⊢
    rcases h with l|⟨j,k,rfl⟩
    · exact Or.inr ⟨i,l,rfl⟩
    · exact Or.inl (by simpa)
  · intro i h
    simp only [affected,neg_neg,mem_union,mem_image] at h ⊢
    rcases h with l|⟨j,k,rfl⟩
    · exact Or.inr ⟨i,l,rfl⟩
    · exact Or.inl (by simpa)
  · intro i h; abel
  · intro i h; abel
  intro i h
  rw [add_neg_cancel_left,mul_comm (spin i y),mul_comm (spin i x)]

theorem exact_slope (u : Agrees D x y) :
    slope D x y = -(loss D x y east + loss D x y north) := by
  rw [slope]
  simp only [OpenHamiltonian.bonds,sum_insert (by decide : east ∉ ({-east,north,-north}:Finset Site)),
    sum_insert (by decide : -east ∉ ({north,-north}:Finset Site)),
    sum_insert (by decide : north ∉ ({-north}:Finset Site)),sum_singleton,symmetry u]
  ring

theorem integer (u : Agrees D x y) : ∃ z : ℤ, slope D x y = 4*z := by
  obtain ⟨a,p⟩ := multiple D x y east
  obtain ⟨b,q⟩ := multiple D x y north
  refine ⟨-(a+b),?_⟩
  rw [exact_slope u,p,q]
  push_cast
  ring

theorem dichotomy (u : Agrees D x y) : slope D x y ≤ 0 ∨ 4 ≤ slope D x y := by
  obtain ⟨z,r⟩ := integer u
  rcases le_or_gt z 0 with v|v
  · exact .inl (by linarith only [r,show (z:ℝ) ≤ 0 by exact_mod_cast v])
  · exact .inr (by linarith only [r,show (1:ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega)])

end Dipolar.FlipSlope
