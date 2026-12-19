module

public import Dipolar.RectangleSplit

/-!
# Summing the energy of one side by transverse separation
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.IntervalPairs Dipolar.RectangleSplit
open Dipolar.OpenHamiltonian Dipolar.StrongPlaquette Dipolar.Corners
open Dipolar.SpectralGap (sign sign_norm)
open Dipolar.Periodization (kernel)
namespace Dipolar.SideSum

def factor (m k : ℕ) : ℝ := (-1:ℝ)^k * (min m (k+1):ℕ)
def total (m : ℕ) := ∑' k : ℕ, kernel true (k+1) * factor m k

theorem factor_eq (m k : ℕ) : loss m (↑(k+1:ℕ)) = factor m k := by
  simp only [IntervalPairs.formula,Int.natAbs_natCast,sign,Periodization.mode,ite_true,
    zpow_natCast,pow_succ,factor]
  ring

theorem exchange_cost {m : ℕ} (h : 0 < m) :
    (∑' a, exchange c₁ a * (loss m a.1 * sign a.2)) = 2*c₁ := by
  have e : loss m 1 = 1 := by
    have r := factor_eq m 0
    rw [factor, min_eq_right (show 0+1 ≤ m from h)] at r
    simpa using r
  have v : loss m (-1) = 1 := by simpa only [IntervalPairs.formula,Int.natAbs_neg,
    SpectralGap.sign_neg] using e
  rw [tsum_eq_sum (s := bonds) (fun a r => by simp [exchange,r])]
  simp only [bonds,sum_insert (by decide : east ∉ ({-east,north,-north}:Finset Site)),
    sum_insert (by decide : -east ∉ ({north,-north}:Finset Site)),
    sum_insert (by decide : north ∉ ({-north}:Finset Site)),sum_singleton,
    exchange,mem_insert,mem_singleton,eq_self,or_true,true_or,ite_true]
  simp [east,north,e,v,IntervalPairs.zero,SpectralGap.sign_zero]
  ring

def raw (m : ℕ) (a : Site) := interaction a * (loss m a.1 * sign a.2)

theorem radial (m : ℕ) : (∑' a, raw m a) = 2 * total m := by
  let f := fun i : ℤ => ∑' j, raw m (i,j)
  have e (i : ℤ) : f (-i) = f i := by
    simp [f,raw,IntervalPairs.formula,SpectralGap.sign_neg,even_left]
  have z : f 0 = 0 := by simp [f,raw,IntervalPairs.zero]
  have c : Summable (raw m) := by
    apply SpectralGap.abs_sum (M := m)
    intro a
    rw [norm_mul,sign_norm,mul_one]
    exact IntervalPairs.bound _ _
  have s : Summable f := c.prod
  have u : Summable (fun n : ℕ => f n) := s.comp_injective Nat.cast_injective
  have v : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    s.comp_injective (neg_injective.comp Nat.cast_injective)
  have r := Summable.tsum_of_nat_of_neg (f := f) u v
  have h (n : ℕ) : f (↑(n+1:ℕ)) = kernel true (n+1) * factor m n := by
    unfold f kernel
    rw [← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [raw,factor_eq]
    simp only [sign,interaction,radiusSq,Nat.cast_add,Nat.cast_one,
      Wave.coefficient,Int.cast_add,Int.cast_one,Int.cast_natCast]
    ring
  rw [c.tsum_prod]
  change ∑' i, f i = _
  simp_rw [e,u.tsum_eq_zero_add,Int.natCast_zero,z,h] at r
  rw [r,total]
  ring

theorem sum {m : ℕ} (p : 0 < m) : side m = 4 * (total m - c₁) := by
  have s : Summable (fun a => exchange c₁ a * (loss m a.1 * sign a.2)) := by
    apply ((exchange_sum c₁).norm.mul_right (m:ℝ)).of_norm_bounded
    intro a
    rw [norm_mul,norm_mul,sign_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (IntervalPairs.bound _ _) (norm_nonneg _)
  have u (a : Site) : straight m a + exchange c₁ a * (loss m a.1 * sign a.2) = raw m a := by
    rw [straight,raw,coupling]
    ring
  have t := (RectangleSplit.summable m).tsum_add s
  simp_rw [u,exchange_cost p,radial] at t
  rw [side]
  linarith only [t]

end Dipolar.SideSum
