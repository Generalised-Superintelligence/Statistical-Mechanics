module

public import Dipolar.LengthScale

/-!
# Uniform first differences at the optimal length
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.RunEnergy (U tail)
open Dipolar.RunLength (E first)
open Dipolar.RunSeries (line)
open Dipolar.FoldedRotation (wave UniformLaw)
open scoped Classical
open Dipolar.LengthScale
namespace Dipolar.EdgeGradient

private lemma comparison {r n b : ℝ} (hr : 4 ≤ r) (h : |n-r| ≤ 2)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |r - r^3/(n*(n+1)+b) - (1+2*(n-r))| ≤ 200/r := by
  let m := 1 + 2*(n-r)
  let u := (n-r)^2 + (n-r) + b
  let D := n*(n+1)+b
  obtain ⟨l,d⟩ := abs_le.mp h
  have rp : 0 < r := by linarith
  have dp : r^2 ≤ 4*D := by
    have k : r/2 ≤ n := by linarith
    have z : (r/2)^2 ≤ n^2 := by gcongr
    unfold D
    nlinarith
  have dp' : 0 < D := by nlinarith
  have M : |m| ≤ 5 := abs_le.mpr (by unfold m; constructor <;> linarith)
  have U : |u| ≤ 7 := by
    apply abs_le.mpr
    unfold u
    constructor <;> nlinarith
  have I : (r - r^3/D - m) * D = r*(u-m^2) - m*u := by
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ dp'.ne']
    unfold m u D
    ring
  have A : |u-m^2| ≤ 32 := by
    apply (abs_sub _ _).trans
    rw [abs_pow]
    exact (add_le_add U (pow_le_pow_left₀ (abs_nonneg _) M 2)).trans (by norm_num)
  change |r - r^3/D - m| ≤ 200/r
  rw [← mul_le_mul_iff_left₀ dp']
  nth_rw 2 [← abs_of_pos dp']
  rw [← abs_mul,I]
  calc
    _ ≤ |r*(u-m^2)| + |m*u| := abs_sub _ _
    _ ≤ r*32 + 5*7 := by rw [abs_mul,abs_mul,abs_of_pos rp]; gcongr
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ rp]
      nlinarith

/-- The scaled forward difference is within a fixed multiple of 1/r of
twice the signed distance from the middle of a lattice bond. -/
theorem gradient {w n : ℕ} (hw : 0 < w) (hr : 4 ≤ center w)
    (h : |(n:ℝ) - center w| ≤ 2) :
    |scale w * step w n - (1+2*((n:ℝ)-center w))| ≤ 201 / center w := by
  have hp : 0 < n := by
    have : (0:ℝ) < n := by linarith [(abs_le.mp h).1]
    exact_mod_cast this
  have e := abs_le.mp (line_error hw)
  have l := abs_le.mp (comparison (n := n) (b := 0) hr h le_rfl zero_le_one)
  have u := abs_le.mp (comparison (n := n) (b := 1/2) hr h (by norm_num) (by norm_num))
  have U : scale w * (4*tail n) ≤ (center w)^3 / (n*(n+1:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (CubeBounds.upper hp)
      (by norm_num : (0:ℝ) ≤ 4)) (factor hw).le).trans_eq ?_
    unfold scale CubeBounds.hi
    field_simp
    norm_num
  have L : (center w)^3 / (n*(n+1:ℝ)+1/2) ≤ scale w * (4*tail n) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (CubeBounds.lower n) (by norm_num : (0:ℝ) ≤ 4)) (factor hw).le)
    unfold scale CubeBounds.lo
    field_simp
    ring
  rw [step,mul_sub,abs_le]
  simp only [add_zero] at l
  rw [show (201:ℝ) / center w = 200 / center w + 1 / center w by ring]
  constructor <;> linarith only [l,u,e,U,L]

end Dipolar.EdgeGradient
