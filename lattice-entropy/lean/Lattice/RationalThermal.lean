module

public import Lattice.PropagationSmooth
public import Lattice.PropagationResidue
public import Lattice.LevelCooling

/-!
# Temperature truncation and uniform rational error
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp
open Lattice.Symbol Lattice.LatticeFourier
open Lattice.CropBox (Grid)
open Lattice.RationalDegree (Band)
open Lattice.Propagation
open Lattice.PropagationFourier
open scoped ContDiff Lattice.Symbol
open Lattice.Atoms (vec)
open Lattice.FlowLogistic (p p_nonneg p_le_one)
open Lattice.RationalGate (approx approx_unit)
open Lattice.FlowRelative (distance)
open Lattice.Cooling (occupation valid)
namespace Lattice.RationalThermal

variable {d : Type*} [Fintype d] {a b c : UnitAddTorus d → ℝ}
  {μ T t C M K : ℝ} {n k : ℕ}

theorem growth (k : ℕ) : ∃ K ≥ (0:ℝ), ∀ n : ℕ, (n:ℝ)^k ≤ K*2^n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)
  obtain ⟨K,hK⟩ := h.bddAbove_range
  refine ⟨max 0 K,le_max_left ..,fun n => ?_⟩
  apply (div_le_iff₀ (by positivity)).mp
  exact (hK (Set.mem_range_self n)).trans (le_max_right ..)

theorem p_order {x y : ℝ} (h : x ≤ y) : 0 ≤ p x-p y ∧ p x-p y ≤ y-x := by
  have b : 0 < (1+Real.exp x)*(1+Real.exp y) := by positivity
  have e : Real.exp y-Real.exp x = Real.exp y*(1-Real.exp (x-y)) := by
    rw [Real.exp_sub]
    field_simp
  rw [p,p,div_sub_div _ _ (by positivity) (by positivity),show
    1*(1+Real.exp y)-(1+Real.exp x)*1 = Real.exp y-Real.exp x by ring]
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)) b.le, (div_le_iff₀ b).mpr ?_⟩
  rw [e,mul_comm (y-x)]
  exact mul_le_mul (by nlinarith [Real.exp_pos x,Real.exp_pos y,mul_pos (Real.exp_pos x) (Real.exp_pos y)]) (by linarith [Real.add_one_le_exp (x-y)])
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) b.le

theorem p_lip (x y : ℝ) : |p x-p y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (p_order h).1,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (p_order h).2
  rw [abs_sub_comm,abs_of_nonneg (p_order h).1,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (p_order h).2

theorem global (hn : 1 ≤ n) (x : ℝ) :
    |approx n x-p x| ≤ (2+|x|)/2^n := by
  rcases le_total |x| (2^n) with h|h
  · exact (RationalGate.error hn h).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))
  exact (RationalGate.crude (approx_unit ..) x).trans
    ((one_le_div (by positivity)).mpr (h.trans (le_add_of_nonneg_left (by norm_num))))

/-- The exponent k is arbitrary. Only 2k derivatives worth of truncation
accuracy are needed once the temperature has been clipped below. -/
theorem thermal {x y : ℝ} (hn : 1 ≤ n) (hu : 1/(n:ℝ)^k ≤ t)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (hx : |x| ≤ M)
    (hy : |x-y| ≤ C/(n:ℝ)^(k+k)) (hK : (n:ℝ)^(k+k) ≤ K*2^n) :
    |p (x/t)-approx n (y/t)| ≤ (C+(2+(M+C))*K)/(n:ℝ)^k := by
  let r := (n:ℝ)^k
  have hr : 1 ≤ r := one_le_pow₀ (by exact_mod_cast hn)
  have rp := zero_lt_one.trans_le hr
  rw [pow_add] at hK hy
  change |x-y| ≤ C/(r*r) at hy
  change r*r ≤ K*2^n at hK
  have tp : 0 < t := lt_of_lt_of_le (by positivity) hu
  have g : |x-y| ≤ C := hy.trans (div_le_self hc (one_le_mul_of_one_le_of_one_le hr hr))
  have u : |y| ≤ M+C := by
    rw [abs_sub_comm] at g
    have z := abs_add_le (y-x) x
    rw [sub_add_cancel] at z
    linarith
  have e : |x/t-y/t| ≤ C/r := by
    rw [← sub_div,abs_div,abs_of_pos tp]
    exact (div_le_div₀ (by positivity) hy (by positivity) hu).trans_eq (by
      change C/(r*r)/(1/r) = C/r
      field_simp)
  have f : |y/t| ≤ (M+C)*r := by
    rw [abs_div,abs_of_pos tp]
    exact (div_le_div₀ (by positivity) u (by positivity) hu).trans_eq (by
      change (M+C)/(1/r) = (M+C)*r;field_simp)
  rw [add_div]
  refine (abs_sub_le _ (p (y/t)) _).trans (add_le_add ((p_lip ..).trans e) ?_)
  rw [abs_sub_comm]
  refine (global hn _).trans ?_
  change _ ≤ (2+(M+C))*K/r
  rw [div_le_div_iff₀ (by positivity) rp]
  calc
    _ ≤ ((2+(M+C))*r)*r := mul_le_mul_of_nonneg_right (by nlinarith) rp.le
    _ = (2+(M+C))*(r*r) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 2+(M+C))).trans_eq (by ring)

#print axioms thermal

end Lattice.RationalThermal
