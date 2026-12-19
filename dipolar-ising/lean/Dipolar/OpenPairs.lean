module

public import Dipolar.TiledSquare
public import Dipolar.Corners

/-!
# The cost of closing the boundary of a square

At displacement a there are exactly |B| minus |B ∩ (B-a)| pairs
added by periodic repetition. Each has absolute spin product one.
The resulting bound is uniform over configurations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Topology Set
open Dipolar.PlaneKernel Dipolar.SpectralLaw Dipolar.SpectralDensity
open Dipolar.Stationary Dipolar.TiledSquare

namespace Dipolar.OpenPairs

def openPair (n : ℕ) (x : Config) (a : Site) :=
  (∑ i ∈ box n, if a+i ∈ box n then spin i x * spin (a+i) x else 0) / area n
def missing (n : ℕ) (a : Site) := 1 - (pairs (box n) a:ℝ) / area n

theorem bounds (n : ℕ) (a : Site) : 0 ≤ missing n a ∧ missing n a ≤ 1 := by
  have h : (pairs (box n) a:ℝ) ≤ area n := by
    unfold area pairs
    exact_mod_cast Finset.card_filter_le _ _
  exact ⟨sub_nonneg.mpr ((div_le_one (area_pos n)).mpr h),
    sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (area_pos n).le)⟩

theorem vanishes (a : Site) : Tendsto (fun n => missing n a) atTop (𝓝 0) := by
  have h := SpectralLaw.limit (fun _ => 1) a
  simp only [mul_one] at h
  simpa only [missing,area,sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub h

theorem bounded (n : ℕ) (x : Config) (a : Site) : ‖openPair n x a‖ ≤ 1 := by
  rw [openPair,norm_div,Real.norm_of_nonneg (area_pos n).le,div_le_one (area_pos n)]
  refine (norm_sum_le _ _).trans ?_
  have e : (∑ _i ∈ box n, (1:ℝ)) = area n := by simp [area]
  rw [← e]
  refine Finset.sum_le_sum fun _ _ => ?_
  split
  · rw [norm_mul,spin_norm,spin_norm,one_mul]
  · simp

theorem boundary (n : ℕ) (x : Config) (a : Site) :
    ‖pair (law n x) a - openPair n x a‖ ≤ missing n a := by
  have h (i : Site) :
      ‖spin i x * spin (a+i) (tile n x) -
        (if a+i ∈ box n then spin i x * spin (a+i) x else 0)‖ =
        1 - (if a+i ∈ box n then (1:ℝ) else 0) := by
    split
    · rename_i u; rw [inside x u,sub_self,norm_zero,sub_self]
    · rw [sub_zero,sub_zero,norm_mul,spin_norm,spin_norm,one_mul]
  rw [pair_eq,openPair,← sub_div,norm_div,Real.norm_of_nonneg (area_pos n).le,
    ← Finset.sum_sub_distrib]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (area_pos n).le).trans ?_
  simp_rw [h]
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,missing,sub_div,
    show (∑ _i ∈ box n, (1:ℝ)) = area n by simp [area],div_self (area_pos n).ne']
  simp [pairs]

@[fun_prop] theorem continuous_openPair (n : ℕ) (a : Site) :
    Continuous (fun x => openPair n x a) := by
  unfold openPair
  refine (continuous_finsetSum _ fun i _ => ?_).div_const _
  by_cases e : a+i ∈ box n
  · simp only [e,ite_true]
    exact (Corners.continuous_spin _).mul (Corners.continuous_spin _)
  · simp only [ite_eq_right e]; exact continuous_const

theorem spin_sum (n : ℕ) (x : Config) : |sampleMean n x| ≤ 1 := by
  rw [← Real.norm_eq_abs,sampleMean,norm_div,Real.norm_of_nonneg (area_pos n).le,
    div_le_one (area_pos n)]
  exact (norm_sum_le _ _).trans (by simp only [spin_norm,Finset.sum_const,nsmul_eq_mul,
    mul_one,area,le_refl])

end Dipolar.OpenPairs
