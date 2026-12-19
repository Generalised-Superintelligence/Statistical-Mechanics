module

public import Continuum.SimplexCancellation

/-!
# Variance and the value at the origin

A single unmarked label leaves a boundary term. Its continuous
extension at zero is evaluated from the derivative of the exponential.
The sum of the two signs has multiplier t coth(t/2).
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators
open Continuum.OrderedBlocks Continuum.MarkedMinimum Continuum.ListMinimum
namespace Continuum.EdgeVariance

variable {ι : Type*} [DecidableEq ι] (u : ι → ℝ) (i : ι)

theorem boundary :
    factor (u i) * total {i} u = u i := by
  rw [reduce _ _ (Finset.singleton_nonempty _),← integral_const_mul]
  have e (p : ℝ) : factor (u i)*response u {i} p =
      -(occupation (p+u i) - occupation p) := by
    rw [show ({i} : Finset ι) = insert i ∅ from rfl, difference u ∅ p (Finset.notMem_empty i),OrderedBlocks.empty,
      OrderedBlocks.empty,neg_sub]
  simp_rw [e]
  rw [integral_neg,(transfer _).2,neg_neg]

theorem ratio : Tendsto (fun t : ℝ => t / factor t) (𝓝[≠] 0) (𝓝 1) := by
  have d : HasDerivAt factor 1 0 := by
    unfold factor
    simpa using! (((hasDerivAt_id' (0:ℝ)).neg.exp).const_sub 1)
  have e := d.tendsto_slope_zero.inv₀ (by norm_num)
  simpa [factor,div_eq_mul_inv,mul_comm] using e

theorem at_zero (q : u i = 0) : total {i} u = 1 := by
  let v (x : ℝ) (j : ι) := u j+x
  have w : Continuous v := continuous_pi fun j => continuous_const.add continuous_id
  have k : Tendsto (fun x => total {i} (v x)) (𝓝[≠] (0:ℝ)) (𝓝 (total {i} u)) := by
    have L := ((continuous_total {i}).comp w).continuousWithinAt (x := 0) (s := {0}ᶜ)
    simpa [ContinuousWithinAt,Function.comp_def,v] using L
  apply tendsto_nhds_unique k
  refine ratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have e : x ≠ 0 := hx
  have a := boundary (v x) i
  rw [show v x i = x by simp [v,q]] at a
  rw [div_eq_iff (factor_ne e),mul_comm]
  exact a.symm

def multiplier (t : ℝ) : ℝ := if t = 0 then 2 else t * (exp t + 1) / (exp t - 1)

theorem both : total {i} u + total {i} (-u) = multiplier (u i) := by
  by_cases h : u i = 0
  · rw [at_zero u i h,at_zero (-u) i (by simp [h]),multiplier,ite_eq_left h]
    norm_num
  have d : exp (u i) - 1 ≠ 0 := sub_ne_zero.mpr (by rwa [Ne,exp_eq_one_iff])
  have e (v : ι → ℝ) (p : v i ≠ 0) : total {i} v = v i / factor (v i) := by
    rw [eq_div_iff (factor_ne p),mul_comm,boundary]
  rw [e u h,e (-u) (by simpa using h),Pi.neg_apply,multiplier,ite_eq_right h,
    factor,factor,neg_neg,exp_neg]
  have a : exp (u i) ≠ 0 := (exp_pos _).ne'
  have b : 1 - exp (u i) ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp d).symm
  have c : 1 - (exp (u i))⁻¹ ≠ 0 := by rw [← exp_neg]; exact factor_ne h
  field_simp
  ring

theorem variance (s : Finset ι) (h : ∑ j ∈ s, u j = 0)
    (k : s.card = 2) (q : i ∈ s) :
    OrbitAverage.cumulant s u = multiplier (u i) := by
  obtain ⟨j,e⟩ := Finset.card_eq_one.mp (show (s.erase i).card = 1 by
    rw [Finset.card_erase_of_mem q,k])
  have a : j ∈ s.erase i := by rw [e];simp
  have g : s.erase j = {i} := by
    rw [← Finset.insert_erase q,e,Finset.erase_insert_of_ne
      (Finset.mem_erase.mp a).1.symm, Finset.erase_singleton]
    rfl
  rw [OrbitAverage.match_kernel,CyclicMinimum.decomposition _ _ h k.ge j
    (Finset.mem_erase.mp a).2,g,both]

end Continuum.EdgeVariance
