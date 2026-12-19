module

public import Lattice.CropBox
public import Lattice.WarmOuterApprox
public import Lattice.SiteTraceTranslate

/-!
# Variance domination for a fixed entropy on an interior occupation range
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical Lattice.Symbol
open Lattice.Symbol Lattice.Crystal
open Continuum.Renyi (entropy)
namespace Lattice.CropDensity

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}
  {u v α : ℝ}

theorem entropy_taylor (hu : 0 < u) (hv : v < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ WarmJensen.TaylorBound (entropy α) (deriv (entropy α)) u v C := by
  have smooth (t : ℝ) (ht : t ∈ Icc u v) : ContDiffAt ℝ 2 (entropy α) t :=
    (WarmCosine.entropy_smooth α ⟨hu.trans_le ht.1,ht.2.trans_lt hv⟩).of_le
      (by norm_num [WarmCosine.smoothOrder])
  have c : ContinuousOn (deriv (deriv (entropy α))) (Icc u v) := by
    intro t ht
    exact (((smooth t ht).derivWithin (m := 1) (by norm_num)).derivWithin (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  refine ⟨max B 0,le_max_right _ _,fun x hx y hy => ?_⟩
  exact WarmApprox.taylor_bound smooth (le_max_right _ _) (fun t ht =>
    (by simpa only [Real.norm_eq_abs] using (hB t ht).trans (le_max_left B 0))) hx hy

theorem entropy_integrable (ha : Occupation a) (hu : 0 < u) (hv : v < 1)
    (hr : ∀ t, a t ∈ Icc u v) : Integrable (fun t => entropy α (a t)) := by
  have c : ContinuousOn (entropy α) (Icc u v) := by
    intro t ht
    exact (WarmCosine.entropy_smooth α ⟨hu.trans_le ht.1,ht.2.trans_lt hv⟩).continuousAt.continuousWithinAt
  have m : Measurable (fun t => entropy α (a t)) := by
    have ma := ha.meas
    unfold entropy
    split <;> fun_prop
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  exact (integrable_const B).mono' m.aestronglyMeasurable (ae_of_all _ fun t => hB _ (hr t))

theorem entropy_bounds (ha : Occupation a) (hα : 0 < α)
    (hu : 0 < u) (hv : v < 1) (hr : ∀ t, a t ∈ Icc u v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset (d → ℤ),
      |SiteTrace.excess ha (entropy α) A| ≤ C*Surface.excess a A ∧
      |OuterTrace.entropyM ha hα A| ≤ C*Surface.excess a A := by
  obtain ⟨C,c,ht⟩ := entropy_taylor (α := α) hu hv
  have hi := entropy_integrable (α := α) ha hu hv hr
  refine ⟨C,c,fun A => ⟨?_,?_⟩⟩
  · have h := WarmJensen.trace_bound_integrable ha A hr hi ht
    rw [← SiteTrace.excess_variance ha]
    exact h
  · let U := InsertionLimit.exhaust (d → ℤ)
    have hU : OuterTrace.Exhausts U := fun j => InsertionLimit.exhaust_eventually j
    have hE := OuterTrace.entropyM_tendsto ha hα hU A
    have hV := OuterVariance.variance_tendsto ha hU A
    apply le_of_tendsto_of_tendsto hE.abs (hV.const_mul C)
    filter_upwards [(Finset.eventually_all A).mpr (fun j _ => hU j)] with n hn
    exact WarmOuterApprox.halfTriple_taylor ha A (U n) hn hr ht

end Lattice.CropDensity
