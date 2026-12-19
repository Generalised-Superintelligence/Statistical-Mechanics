module

public import Dipolar.WallOrder

/-!
# Cost of an isolated spin reversal

Separate the vertical line from the other columns. The exchange
on a vertical bond enters with a fixed sign. On horizontal bonds
the exchange depends on the column of the reversed spin.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.IntervalPairs Dipolar.RectangleSplit
open Dipolar.OpenHamiltonian Dipolar.StrongPlaquette Dipolar.Corners
open Dipolar.SpectralGap (sign sign_norm)
open Dipolar.Periodization (kernel)
open Dipolar.PlaneEnergy Dipolar.TiedBackground Dipolar.WallProfile
namespace Dipolar.SingleSite

def price (w : ℕ) (i : ℤ) (J : ℝ) :=
  CheckerSelection.single - side 1 - 4 * (J-c₁) + WallSeries.field w i J

def raw (w : ℕ) (i : ℤ) (a : Site) := interaction a * (bond w i a.1 * sign a.2)
def short (w : ℕ) (i : ℤ) (J : ℝ) (a : Site) := exchange J a * (bond w i a.1 * sign a.2)

theorem long_sum (w : ℕ) (i : ℤ) : Summable (raw w i) := by
  apply SpectralGap.abs_sum (M := 1)
  intro a
  rw [norm_mul,sign_norm,mul_one]
  exact WallProfile.bound _ _ _

theorem short_sum (w : ℕ) (i : ℤ) (J : ℝ) : Summable (short w i J) := by
  apply ((exchange_sum J).norm).of_norm_bounded
  intro a
  rw [short,norm_mul,norm_mul,sign_norm,mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (WallProfile.bound _ _ _)

theorem four (w : ℕ) (i : ℤ) (J : ℝ) :
    (∑' a, short w i J a) = 2*J*(bond w i 1 - 1) := by
  rw [tsum_eq_sum (s := bonds) (fun a r => by simp [short,exchange,r])]
  simp only [bonds,sum_insert (by decide : east ∉ ({-east,north,-north}:Finset Site)),
    sum_insert (by decide : -east ∉ ({north,-north}:Finset Site)),
    sum_insert (by decide : north ∉ ({-north}:Finset Site)),sum_singleton,
    short,exchange,mem_insert,mem_singleton,eq_self,or_true,true_or,ite_true]
  simp [east,north,WallProfile.origin,WallProfile.symmetry,SpectralGap.sign_neg,
    SpectralGap.sign_zero,SpectralGap.sign_one]
  ring

theorem vertical (w : ℕ) (i : ℤ) : (∑' j, raw w i (0,j)) =
    2 * bulk neel c₁ + side 1 / 2 - 2*c₁ := by
  let g := fun j : ℤ => exchange c₁ (0,j) * sign j
  have z (j : ℤ) (v : j ∉ ({1,-1}:Finset ℤ)) : g j = 0 := by
    simp only [mem_insert,mem_singleton,not_or] at v
    simp [g,exchange,bonds,east,north,v.1,v.2]
  have h : Summable g := summable_of_ne_finset_zero z
  have t : ∑' j, g j = -(2*c₁) := by
    rw [tsum_eq_sum z]
    simp [g,exchange,bonds,east,north,SpectralGap.sign_neg,SpectralGap.sign_one]
    ring
  have e (j : ℤ) : raw w i (0,j) = AxisCutoff.axial j + g j := by
    simp only [raw,WallProfile.origin,one_mul,AxisCutoff.axial,coupling,g]
    ring
  simp_rw [e]
  rw [AxisCutoff.summable.tsum_add h,AxisCutoff.column,t,sub_eq_add_neg]

theorem radial (w : ℕ) (i : ℤ) :
    (∑' a, raw w i a) = 2 * bulk neel c₁ + side 1 / 2 - 2*c₁ + 2 * WallSeries.total w i := by
  let f := fun k : ℤ => ∑' j, raw w i (k,j)
  have e (k : ℤ) : f (-k) = f k := by
    simp [f,raw,WallProfile.symmetry,even_left]
  have z : f 0 = _ := vertical w i
  have c := long_sum w i
  have s : Summable f := c.prod
  have u : Summable (fun n : ℕ => f n) := s.comp_injective Nat.cast_injective
  have v : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    s.comp_injective (neg_injective.comp Nat.cast_injective)
  have r := Summable.tsum_of_nat_of_neg (f := f) u v
  have h (n : ℕ) : f (↑(n+1:ℕ)) = kernel true (n+1) * bond w i (n+1) := by
    unfold f kernel
    rw [← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [raw,sign,interaction,radiusSq,Nat.cast_add,Nat.cast_one,
      Wave.coefficient,Int.cast_add,Int.cast_one,Int.cast_natCast]
    ring
  rw [c.tsum_prod]
  change ∑' k, f k = _
  simp_rw [e,u.tsum_eq_zero_add,Int.natCast_zero,z,h] at r
  rw [r,WallSeries.total]
  ring

theorem point {w : ℕ} (p : 0 < w) (q a : Site) :
    mid (phase w) q a = 2 * (bond w q.1 a.1 * sign a.2) := by
  rcases q with ⟨i,j⟩
  rcases a with ⟨k,l⟩
  simp only [mid,Prod.mk_add_mk,show -((k,l):Site) = (-k,-l) by rfl,read p,sign_add,
    SpectralGap.sign_neg,bond]
  linear_combination PatternTable.run w i * (PatternTable.run w (k+i) +
    PatternTable.run w (-k+i)) * sign l * sign_square j

theorem identity {w : ℕ} (p : 0 < w) (q : Site) (J : ℝ) :
    HasSum (fun a => coupling J a * mid (phase w) q a) (-price w q.1 J) := by
  have h := (((long_sum w q.1).hasSum.sub (short_sum w q.1 J).hasSum).mul_left (2:ℝ))
  rw [radial,four] at h
  have e : -price w q.1 J = 2 * (2 * bulk neel c₁ + side 1 / 2 - 2*c₁ +
      2 * WallSeries.total w q.1 - 2*J*(bond w q.1 1 - 1)) := by
    unfold price WallSeries.field CheckerSelection.single c₁
    ring
  rw [e]
  apply h.congr_fun
  intro a
  simp only [point p,raw,short,coupling]
  ring

end Dipolar.SingleSite
