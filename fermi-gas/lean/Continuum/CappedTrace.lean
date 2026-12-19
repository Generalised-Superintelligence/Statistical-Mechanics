module

public import Continuum.LocalShift

/-!
# The spectral cost of a family of rank-one forms
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
namespace Continuum.CappedTrace

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {ι : Type*} {e : ι → ℝ} {v : ι → H} {r : ℝ}

theorem restrict (r : ℝ) (e : ι → ℝ) (t : ℝ) :
    (Ioo 0 r).indicator (count e) t = count (fun i => min r (e i)) t := by
  unfold count
  by_cases p : t ∈ Ioo (0:ℝ) r
  · rw [indicator_of_mem p]
    apply tsum_congr
    intro i
    simp only [LevelCount.mark,indicator,Ioo,mem_ofPred_eq,lt_min_iff,p.2,true_and]
  rw [indicator_of_notMem p]
  have z (i : ι) : LevelCount.mark (min r (e i)) t = 0 :=
    indicator_of_notMem (show t ∉ Ioo 0 (min r (e i))
      from fun k => p ⟨k.1,k.2.trans_le (min_le_left ..)⟩) _
  simp [z]

theorem cap (s : Summable e) (p : ∀ i, 0 ≤ e i) (a : 0 < r) :
    (∫ x in Ioo 0 r, count e x) = ∑' i, min r (e i) := by
  have t := s.of_nonneg_of_le (fun i => le_min a.le (p i)) (fun i => min_le_right r (e i))
  rw [← integral_indicator measurableSet_Ioo]
  simp_rw [restrict]
  exact LevelCount.integral t (fun i => le_min a.le (p i))

def empty (s : Spectrum A) : Spectrum (0 : H →L[ℂ] H) where
  I := s.I
  basis := s.basis
  level := fun _ => 0
  positive := fun _ => le_rfl
  finite := summable_zero
  eigen := by simp
  compact := isCompactOperator_zero
  symm := by intro x y; simp

theorem bound (s : Spectrum A) (p : Summable (mass v))
    (h : ∀ x, quad A x ≤ quad (GramSeries.op v) x) (a : 0 < r) :
    ∑' i, min r (s.level i) ≤ ∑' i, min r (mass v i) := by
  have z (x : H) : quad A x - quad (0 : H →L[ℂ] H) x ≤ quad (GramSeries.op v) x := by
    simpa only [quad,zero_apply,inner_zero_right,Complex.zero_re,sub_zero] using h x
  have b := ShiftBudget.truncate s (empty s) p z (above p a)
    (show volume (Ioo 0 r) ≠ ⊤ by simp)
  have k (y : ℝ) : count (empty s).level y = 0 := by
    change count (fun _ : s.I => 0) y = 0
    simp [count,LevelCount.mark]
  simp_rw [k,sub_zero,max_eq_left (LevelCount.nonneg _ _),Real.volume_real_Ioo,sub_zero,
    max_eq_left a.le] at b
  rwa [cap s.finite s.positive a,ShiftBudget.cap p a] at b

end Continuum.CappedTrace
