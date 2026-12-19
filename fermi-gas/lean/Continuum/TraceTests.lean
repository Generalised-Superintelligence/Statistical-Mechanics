module

public import Continuum.SpectrumTrace
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Resolvent, variance and entropy traces with multiplicity
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (price test)
open Continuum.LogResolvent (ell)
open Continuum.LevelCount (mark count)
open Continuum.SpectrumCount (domain density Light)
open Continuum.SpectrumTrace (Test)
namespace Continuum.TraceTests

variable {z α : ℝ}

theorem den (l : -1 < z) (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : 1+z*t ≠ 0 := by
  rcases h.1.eq_or_lt with a|a
  · rw [← a,mul_zero,add_zero]; exact one_ne_zero
  exact (show 0 < 1+z*t by nlinarith [mul_lt_mul_of_pos_right l a,h.2]).ne'

theorem resolvent (l : -1 < z) : Test (test z) := by
  refine ⟨by simp [test],?_,?_⟩
  · exact continuousOn_id.div₀ (by fun_prop) (den l)
  intro t h
  exact differentiableAt_id.div (by fun_prop) (den l t (Ioo_subset_Icc_self h))

theorem logarithm (l : -1 < z) : Test (ell z) := by
  refine ⟨by simp [ell],?_,?_⟩
  · exact ContinuousOn.log (by fun_prop) (den l)
  intro t h
  exact DifferentiableAt.log (by fun_prop) (den l t (Ioo_subset_Icc_self h))

theorem variance : Test VarianceResolvent.variance := by
  refine ⟨by simp [VarianceResolvent.variance],?_,?_⟩
  · unfold VarianceResolvent.variance; fun_prop
  intro t _
  unfold VarianceResolvent.variance; fun_prop

theorem entropy (p : 0 < α) : Test (Renyi.entropy α) := by
  refine ⟨?_,?_,fun _ k => TestDerivative.entropy k α⟩
  · simp [Renyi.entropy,Real.zero_rpow p.ne']
  by_cases m : α = 1
  · rw [show Renyi.entropy α = fun t => -(t*Real.log t) - (1-t)*Real.log (1-t)
      by funext t; simp [Renyi.entropy,m]]
    have c : Continuous (fun t : ℝ => -(t*Real.log t)) := continuous_neg.comp Real.continuous_mul_log
    have w : Continuous (fun t : ℝ => (1-t)*Real.log (1-t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (c.sub w).continuousOn
  rw [show Renyi.entropy α = fun t => Real.log (t^α+(1-t)^α)/(1-α)
    by funext t; simp [Renyi.entropy,m]]
  refine ContinuousOn.div_const (ContinuousOn.log
    ((continuousOn_id.rpow_const (fun _ _ => Or.inr p.le)).add
      ((continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr p.le))) ?_) _
  intro t k
  change t^α + (1-t)^α ≠ 0
  rcases k.1.eq_or_lt with a|a
  · simp [← a,Real.zero_rpow p.ne']
  exact (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos a _)
    (Real.rpow_nonneg (sub_nonneg.mpr k.2) _)).ne'

variable {ι : Type*} {e : ι → ℝ} {q : ℝ}

theorem ordinary (s : Summable e) (v : ∀ i, e i ∈ Icc (0:ℝ) 1) :
    Tails domain (density e) 1 (∑' i, e i) := by
  simpa only [Real.rpow_one] using SpectrumCount.tails s (fun i => (v i).1)
    zero_lt_one le_rfl (by simpa only [Real.rpow_one])

theorem formula (s : Summable e) (v : ∀ i, e i ∈ Icc (0:ℝ) 1)
    (a : Light e) (p : 0 < α) :
    HasSum (fun i => Renyi.entropy α (e i))
      (coefficient domain (density e) (Renyi.entropy α)).re := by
  have d := SpectrumCount.derivative s (fun i => (v i).1) a p
  rw [SpectrumTrace.evaluate s v (entropy p) d,Complex.ofReal_re]
  exact (SpectrumTrace.sum s v (entropy p) d).summable.hasSum

end Continuum.TraceTests
