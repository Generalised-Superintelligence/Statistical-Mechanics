module

public import Dipolar.RotationMean

/-!
# Uniform spacing from rounding an irrational slope
-/

@[expose] public section
noncomputable section
open Real Set Topology Filter Function MeasureTheory
open scoped Classical
open intervalIntegral
namespace Dipolar.FoldedRotation

/-- Folding the fractional part about the midpoint of a unit interval. -/
def wave (x : ℝ) := |2 * Int.fract x - 1|

lemma range (x : ℝ) : wave x ∈ Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

private lemma mean {f : ℝ → ℝ} (hc : Continuous f) :
    (∫ x in (0:ℝ)..1, f (wave x)) = ∫ x in (0:ℝ)..1, f x := by
  have E (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : wave x = |2*x-1| := by
    rw [uIcc_of_le zero_le_one] at hx
    rcases hx.2.eq_or_lt with h|h
    · rw [h]
      norm_num [wave]
    · rw [wave, Int.fract_eq_self.mpr ⟨hx.1,h⟩]
  let g (x : ℝ) := f |2*x-1|
  have hg : Continuous g := by unfold g; fun_prop
  have L : (∫ x in (0:ℝ)..(1/2), g x) = (1/2) * ∫ x in (0:ℝ)..1, f x := by
    have e : EqOn g (fun x => f (-2*x+1)) (uIcc (0:ℝ) (1/2)) := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      simp only [g, abs_of_nonpos (show 2*x-1 ≤ 0 by linarith [hx.2])]
      ring_nf
    rw [integral_congr e, integral_comp_mul_add f (by norm_num : (-2:ℝ) ≠ 0)]
    norm_num [smul_eq_mul]
    rw [integral_symm]
    ring
  have R : (∫ x in (1/2:ℝ)..1, g x) = (1/2) * ∫ x in (0:ℝ)..1, f x := by
    have e : EqOn g (fun x => f (2*x+ -1)) (uIcc (1/2:ℝ) 1) := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      dsimp [g]
      rw [abs_of_nonneg (show 0 ≤ 2*x-1 by linarith [hx.1]),sub_eq_add_neg]
    rw [integral_congr e, integral_comp_mul_add f (by norm_num : (2:ℝ) ≠ 0)]
    norm_num [smul_eq_mul,one_div]
  calc
    _ = ∫ x in (0:ℝ)..1, g x := integral_congr fun x hx => congrArg f (E x hx)
    _ = _ := by
      rw [← integral_add_adjacent_intervals (hg.intervalIntegrable 0 (1/2))
        (hg.intervalIntegrable _ 1), L, R]
      ring

/-- The empirical law of initial segments converges weakly to the uniform
probability measure on the unit interval. -/
def UniformLaw (s : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Tendsto
    (fun n : ℕ => (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (s k))
    atTop (𝓝 (∫ x in (0:ℝ)..1, f x))

theorem uniform {a : ℝ} (ha : Irrational a) (x : ℝ) :
    UniformLaw (fun k => wave (x+a*k)) := by
  intro f cf
  let G := AddCircle.liftIco (1:ℝ) 0 (fun z => f |2*z-1|)
  have h : Continuous G :=
    AddCircle.liftIco_zero_continuous (by norm_num) (by fun_prop)
  have E (t : ℝ) : G ↑t = f (wave t) := by
    rw [← AddCircle.coe_fract t]
    exact AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have lim := RotationMean.circle ha h x
  simp only [E,mean cf] at lim
  exact lim

/-- Vanishing deterministic errors are harmless, even at ties. -/
theorem perturb {a x : ℝ} (ha : Irrational a) {s : ℕ → ℝ}
    (e : Tendsto (fun k => s k - wave (x+a*k)) atTop (𝓝 0)) :
    UniformLaw s := by
  intro f cf
  have t : Tendsto (fun k => f (s k) - f (wave (x+a*k))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-1:ℝ) 2)
        cf.continuousOn) ε hε
    filter_upwards [Metric.tendsto_nhds.mp e (min δ 1) (by positivity)] with k hk
    rw [Real.dist_eq,sub_zero,lt_min_iff] at hk
    rw [Real.dist_eq,sub_zero,← Real.dist_eq]
    have b := range (x+a*k)
    exact H _ (by constructor <;> linarith [b.1,b.2,(abs_lt.mp hk.2).1,(abs_lt.mp hk.2).2])
      _ ⟨by linarith [b.1],by linarith [b.2]⟩ (by rw [Real.dist_eq]; exact hk.1)
  have H := t.cesaro.add (uniform ha x f cf)
  simpa only [Finset.sum_sub_distrib, mul_sub, sub_add_cancel, zero_add] using H

end Dipolar.FoldedRotation
