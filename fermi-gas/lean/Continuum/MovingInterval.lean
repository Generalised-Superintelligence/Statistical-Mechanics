module

public import Continuum.ThresholdOverlap

/-!
# Integration of intervals with random centers and radii

The center can be an arbitrary measurable function. Only the weighted
radius enters the integral. The endpoint choice permits a pointwise
domination even when the random variable has an atom.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Continuum.ThresholdSpectrum Continuum.ThresholdOverlap
namespace Continuum.MovingInterval

def cover (c r s : ℝ) := if |s-c| ≤ r then (1 : ℝ) else 0

theorem nonneg (c r s : ℝ) : 0 ≤ cover c r s := by unfold cover; split <;> simp

theorem indicator (c r : ℝ) :
    cover c r = (Icc (c-r) (c+r)).indicator (fun _ => (1:ℝ)) := by
  ext s
  simp only [Set.indicator,mem_Icc,cover]
  grind

theorem line (c : ℝ) {r : ℝ} (p : 0 ≤ r) : (∫ s, cover c r s) = 2*r := by
  rw [indicator,integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,
    smul_eq_mul,mul_one,show c+r-(c-r) = 2*r by ring,max_eq_left (by positivity : 0 ≤ 2*r)]

theorem finite (c r : ℝ) : Integrable (cover c r) := by
  rw [indicator]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

variable (m : Measure ℝ) [IsProbabilityMeasure m]

def mass (c r w : ℝ → ℝ) (s : ℝ) :=
  ∫ u, w u * cover (c u) (r u) s ∂m

variable {c r w : ℝ → ℝ}

theorem swap (mc : Measurable c) (mr : Measurable r) (mw : Measurable w)
    (pr : ∀ u, 0 ≤ r u) (i : Integrable (fun u => w u * r u) m) :
    Integrable (fun p : ℝ × ℝ => w p.2 * cover (c p.2) (r p.2) p.1) (volume.prod m) := by
  have h : Measurable (fun p : ℝ × ℝ => w p.2 * cover (c p.2) (r p.2) p.1) := by
    unfold cover
    exact (mw.comp measurable_snd).mul (Measurable.ite
      (measurableSet_le (by fun_prop) (mr.comp measurable_snd)) measurable_const measurable_const)
  refine (integrable_prod_iff' h.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun u => (finite (c u) (r u)).const_mul (w u),?_⟩
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nonneg _ _ _),integral_const_mul,line _ (pr _)]
  simpa only [abs_mul,abs_of_nonneg (pr _),mul_left_comm (2:ℝ)] using i.abs.const_mul 2

theorem compute (mc : Measurable c) (mr : Measurable r) (mw : Measurable w)
    (pr : ∀ u, 0 ≤ r u) (i : Integrable (fun u => w u * r u) m) :
    Integrable (mass m c r w) ∧ (∫ s, mass m c r w s) = 2*∫ u, w u*r u ∂m := by
  have j := swap m mc mr mw pr i
  refine ⟨j.integral_prod_left, ?_⟩
  unfold mass
  rw [integral_integral_swap (f := fun s u => w u * cover (c u) (r u) s) j]
  simp only [integral_const_mul,line _ (pr _),mul_left_comm _ (2:ℝ)]

omit [IsProbabilityMeasure m] in
theorem integrable (mc : Measurable c) (mr : Measurable r) (i : Integrable w m) (s : ℝ) :
    Integrable (fun u => w u * cover (c u) (r u) s) m := by
  apply i.mul_bdd (c := 1)
  · unfold cover
    exact (Measurable.ite (measurableSet_le (by fun_prop) mr) measurable_const
      measurable_const).aestronglyMeasurable
  exact ae_of_all _ fun u => by unfold cover; split <;> simp

theorem dominate {δ s a b : ℝ} (mc : Measurable c) (mr : Measurable r)
    (q : ∀ u, step δ a u ≠ step δ b u → |s-c u| ≤ r u) :
    |survival m δ a - survival m δ b| ≤ mass m c r (fun _ => 1) s := by
  rw [survival,survival,← integral_sub (bounded m _ _) (bounded m _ _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((bounded m _ _).sub (bounded m _ _)).norm
      (integrable m mc mr (integrable_const _) _) fun u => ?_)
  simp only [Real.norm_eq_abs,one_mul]
  by_cases h : step δ a u = step δ b u
  · rw [h,sub_self,abs_zero]
    exact nonneg _ _ _
  rw [cover,ite_eq_left (q u h)]
  have h₁ := limits δ a u
  have h₂ := limits δ b u
  rw [mem_Icc] at h₁ h₂
  grind

end Continuum.MovingInterval
