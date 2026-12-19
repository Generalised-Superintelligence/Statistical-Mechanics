module

public import Continuum.AbsoluteCosine

/-!
# The window of a random threshold

Use the difference of two independent draws to keep the window real.
The singular cosine integral is absolutely convergent for every law,
including laws with atoms or with no moments.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace Continuum.ThresholdSpectrum

def overlap (h z : ℝ) := max (|h|-|z|) 0

theorem symmetric (h z : ℝ) :
    overlap h z = (|z+h|+|z-h|)/2-|z| := by
  unfold overlap
  grind

open AbsoluteCosine in
theorem translate (h z : ℝ) :
    (∫ t, cos (t*z) * test h 0 t) = overlap h z := by
  have e (t : ℝ) :
      cos (t*z) * test h 0 t = (test (z+h) 0 t + test (z-h) 0 t)/2 - test z 0 t := by
    unfold test
    rw [mul_add t z h,mul_sub t z h,cos_add,cos_sub]
    ring
  simp_rw [e]
  have j : Integrable (fun t => (test (z+h) 0 t + test (z-h) 0 t)/2) :=
    ((integrable _ _).add (integrable _ _)).div_const _
  rw [integral_sub j (integrable z 0),integral_div,integral_add (integrable _ _) (integrable _ _),
      formula,formula,formula,symmetric]

variable (m : Measure ℝ) [IsProbabilityMeasure m]

def window (t : ℝ) :=
  ∫ z : ℝ × ℝ, cos (t*(z.1-z.2)) ∂m.prod m

theorem square (t : ℝ) :
    window m t = (∫ u, cos (t*u) ∂m)^2 + (∫ u, sin (t*u) ∂m)^2 := by
  have c : Integrable (fun u => cos (t*u)) m :=
    Cosine.bounded (by fun_prop) (fun _ => abs_cos_le_one _)
  have s : Integrable (fun u => sin (t*u)) m :=
    Cosine.bounded (by fun_prop) (fun _ => abs_sin_le_one _)
  unfold window
  simp only [mul_sub,cos_sub]
  rw [integral_add (c.mul_prod c) (s.mul_prod s),integral_prod_mul (fun u => cos (t*u)) (fun u => cos (t*u)),
    integral_prod_mul (fun u => sin (t*u)) (fun u => sin (t*u)),sq,sq]

theorem valid (t : ℝ) : window m t ∈ Icc (0:ℝ) 1 := by
  refine ⟨by rw [square]; positivity,?_⟩
  have i : Integrable (fun z : ℝ × ℝ => cos (t*(z.1-z.2))) (m.prod m) :=
    Cosine.bounded (by fun_prop) (fun _ => abs_cos_le_one _)
  simpa [window] using integral_mono i (integrable_const (1:ℝ)) (fun _ => cos_le_one _)

theorem measurable : Measurable (window m) := by
  unfold window
  exact (StronglyMeasurable.integral_prod_right' (ν := m.prod m) (f := fun p : ℝ × (ℝ × ℝ) =>
    cos (p.1*(p.2.1-p.2.2))) (by fun_prop)).measurable

theorem gap (h r : ℝ) :
    RayFormula.gap (fun t => window m (r*t)) h =
      ∫ z : ℝ × ℝ, overlap h (r*(z.1-z.2)) ∂m.prod m := by
  let f := fun (t : ℝ) (z : ℝ × ℝ) => cos (t*(r*(z.1-z.2))) * AbsoluteCosine.test h 0 t
  have i : Integrable (Function.uncurry f) (volume.prod (m.prod m)) := by
    refine ((AbsoluteCosine.integrable h 0).comp_fst _).mono'
      (Measurable.aestronglyMeasurable (by unfold Function.uncurry f AbsoluteCosine.test; fun_prop))
      (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry,f,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (AbsoluteCosine.nonneg _ _ _)]
    exact mul_le_of_le_one_left (AbsoluteCosine.nonneg _ _ _) (abs_cos_le_one _)
  calc
    _ = ∫ t, ∫ z, f t z ∂m.prod m := by
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      simp only [f,window,mul_left_comm t r,← mul_assoc r t,integral_mul_const,
        AbsoluteCosine.test,zero_pow (by decide : 2 ≠ 0),zero_add,mul_div_assoc]
    _ = _ := by
      rw [integral_integral_swap i]
      exact integral_congr_ae (ae_of_all _ fun z => translate h _)

end Continuum.ThresholdSpectrum
