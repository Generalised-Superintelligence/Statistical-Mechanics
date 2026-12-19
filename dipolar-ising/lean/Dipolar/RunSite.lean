module

public import Dipolar.RunSeries
public import Dipolar.OrdinaryTie

/-!
# The field at a site of an ordinary stripe

Separate the vertical line from the other columns. The exchange
on a vertical bond enters with a fixed sign. On horizontal bonds
the exchange depends on the column of the reversed spin.
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.PlaneKernel Dipolar.IntervalPairs Dipolar.RectangleSplit
open Dipolar.OpenHamiltonian Dipolar.StrongPlaquette Dipolar.Corners
open Dipolar.Periodization (kernel)
open Dipolar.PlaneEnergy Dipolar.WallProfile
open Dipolar.TiedBackground (mid)
open Dipolar.StaggeredSelection (zetaThree cube)
open Dipolar.OrdinaryTie (phase read)
namespace Dipolar.RunSite

def price (w : ℕ) (i : ℤ) (J : ℝ) :=
  4*J - 4*zetaThree + RunSeries.field w i J

def raw (w : ℕ) (i : ℤ) (a : Site) := interaction a * (bond w i a.1)
def short (w : ℕ) (i : ℤ) (J : ℝ) (a : Site) := exchange J a * (bond w i a.1)

theorem long_sum (w : ℕ) (i : ℤ) : Summable (raw w i) := by
  apply SpectralGap.abs_sum (M := 1)
  intro a
  exact WallProfile.bound _ _ _

theorem short_sum (w : ℕ) (i : ℤ) (J : ℝ) : Summable (short w i J) := by
  apply ((exchange_sum J).norm).of_norm_bounded
  intro a
  rw [short,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (WallProfile.bound _ _ _)

theorem four (w : ℕ) (i : ℤ) (J : ℝ) :
    (∑' a, short w i J a) = 2*J*(bond w i 1 + 1) := by
  rw [tsum_eq_sum (s := bonds) (fun a r => by simp [short,exchange,r])]
  simp only [bonds,sum_insert (by decide : east ∉ ({-east,north,-north}:Finset Site)),
    sum_insert (by decide : -east ∉ ({north,-north}:Finset Site)),
    sum_insert (by decide : north ∉ ({-north}:Finset Site)),sum_singleton,
    short,exchange,mem_insert,mem_singleton,eq_self,or_true,true_or,ite_true]
  simp [east,north,WallProfile.origin,WallProfile.symmetry]
  ring

theorem natural (J : ℝ) (n : ℕ) : coupling J (0,n) =
    (1/(n:ℝ)^3 - if n = 1 then J else 0) := by
  have e : (n:ℝ)^2 = 1 ↔ n = 1 := by
    constructor
    · intro h
      have g : (n:ℝ) = 1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      exact_mod_cast g
    · rintro rfl
      norm_num
  have r : ((n:ℝ)^2) ^ (-(3/2:ℝ)) = 1/(n:ℝ)^3 := by
    by_cases h : n = 0
    · norm_num [h,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)]
    rw [GaussianMoment.value (by positivity),sqrt_sq (Nat.cast_nonneg _)]
    field_simp
  simp only [OpenHamiltonian.formula,radiusSq,Int.cast_zero,Int.cast_natCast,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,e,r]

theorem axis (n : ℕ) : interaction (0,n) = cube n := by
  simpa [coupling,exchange,cube] using natural 0 n

theorem vertical (w : ℕ) (i : ℤ) : (∑' j, raw w i (0,j)) = 2*zetaThree := by
  let f := fun j : ℤ => raw w i (0,j)
  have e (j : ℤ) : f (-j) = f j := by simp [f,raw,even_right]
  have s : Summable f := (long_sum w i).prod_factor 0
  have u : Summable (fun n : ℕ => f n) := s.comp_injective Nat.cast_injective
  have v : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    s.comp_injective (neg_injective.comp Nat.cast_injective)
  have r := Summable.tsum_of_nat_of_neg (f := f) u v
  simp only [e] at r
  simp only [f,raw,WallProfile.origin,mul_one,axis,PlaneKernel.origin] at r
  simp only [raw,WallProfile.origin,mul_one,zetaThree]
  linarith only [r]

theorem radial (w : ℕ) (i : ℤ) :
    (∑' a, raw w i a) = 2*zetaThree + 2 * RunSeries.total w i := by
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
  have h (n : ℕ) : f (↑(n+1:ℕ)) = kernel false (n+1) * bond w i (n+1) := by
    unfold f kernel
    rw [← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [raw,Periodization.mode,Bool.false_eq_true,ite_false,interaction,radiusSq,Nat.cast_add,Nat.cast_one,
      Wave.coefficient,Int.cast_add,Int.cast_one,Int.cast_natCast]
    ring
  rw [c.tsum_prod]
  change ∑' k, f k = _
  simp_rw [e,u.tsum_eq_zero_add,Int.natCast_zero,z,h] at r
  rw [r,RunSeries.total]
  ring

theorem point {w : ℕ} (p : 0 < w) (q a : Site) :
    mid (phase w) q a = 2 * (bond w q.1 a.1) := by
  rcases q with ⟨i,j⟩
  rcases a with ⟨k,l⟩
  simp only [mid,Prod.mk_add_mk,show -((k,l):Site) = (-k,-l) by rfl,read p,bond]
  ring

theorem identity {w : ℕ} (p : 0 < w) (q : Site) (J : ℝ) :
    HasSum (fun a => coupling J a * mid (phase w) q a) (-price w q.1 J) := by
  have h := (((long_sum w q.1).hasSum.sub (short_sum w q.1 J).hasSum).mul_left (2:ℝ))
  rw [radial,four] at h
  have e : -price w q.1 J = 2 * (2*zetaThree +
      2 * RunSeries.total w q.1 - 2*J*(bond w q.1 1 + 1)) := by
    unfold price RunSeries.field
    ring
  rw [e]
  apply h.congr_fun
  intro a
  simp only [point p,raw,short,coupling]
  ring

end Dipolar.RunSite
