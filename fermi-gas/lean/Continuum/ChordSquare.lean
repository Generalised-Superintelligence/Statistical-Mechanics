module

public import Continuum.ChordSquareProfile

/-!
# The square phase integral is the oscillatory boundary integral

The symmetric square reduces to a triangle. Difference coordinates,
the two logarithms, dilation, and midpoint reflection identify the
profile in the existing radius average.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open Continuum.OffBandLog (ell band)
open Continuum.ChordPhase (phase profile)

namespace Continuum.ChordSquare

def integrand (v R p q : ℝ) : ℝ :=
  Real.sin (R*(p-q))/(p-q)^2 * phase v (ell p - ell q)

theorem symmetric (v R : ℝ) (p : ℝ × ℝ) :
    Function.uncurry (integrand v R) p.swap = Function.uncurry (integrand v R) p := by
  rcases p with ⟨p,q⟩
  change integrand v R q p = integrand v R p q
  unfold integrand
  rw [show q-p = -(p-q) by ring,show ell q - ell p = -(ell p - ell q) by ring,
    mul_neg,Real.sin_neg,neg_sq,phase_neg,neg_div,neg_mul_neg]

theorem diagonal (v R p : ℝ) : integrand v R p p = 0 := by
  simp [integrand]

theorem inner_integral (v R : ℝ) {d : ℝ} (hd : 0 < d) (h₂ : d < 2) :
    (∫ q in Ioo (-1) (1-d), integrand v R (d+q) q) =
      Real.sin (R*d)/d * profile v d := by
  simp only [integrand,add_sub_cancel_right]
  rw [integral_const_mul,inner_phase_integral v hd h₂]
  field_simp

theorem extend_integral (v R : ℝ) :
    (∫ d in Ioo (0:ℝ) 2, Real.sin (R*d)/d * profile v d) =
      ∫ d in Ioi (0:ℝ), Real.sin (R*d)/d * profile v d := by
  let f := fun d : ℝ => Real.sin (R*d)/d * profile v d
  have hs : Ioi (0:ℝ) ∩ Ioo 0 2 = Ioo 0 2 :=
    inter_eq_right.mpr Ioo_subset_Ioi_self
  calc
    _ = ∫ d in Ioi (0:ℝ), (Ioo 0 2).indicator f d := by
      rw [setIntegral_indicator measurableSet_Ioo,hs]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro d hd
      change (Ioo (0:ℝ) 2).indicator f d = f d
      by_cases h : d < 2
      · rw [indicator_of_mem (show d ∈ Ioo (0:ℝ) 2 from ⟨hd,h⟩)]
      · rw [indicator_of_notMem (show d ∉ Ioo (0:ℝ) 2 from fun p => h p.2)]
        dsimp [f]
        rw [profile_zero v (le_of_not_gt h),mul_zero]

/-- Exact identification of the square integral with the boundary
integral used in the scale-averaging theorem. -/
theorem formula (v R : ℝ)
    (hi : Integrable (Function.uncurry (integrand v R))
      ((volume.restrict band).prod (volume.restrict band))) :
    (1 / Real.pi^2) *
      (∫ p in band, ∫ q in band,
        Real.sin (R * (p-q)) / (p-q)^2 * phase v (ell p - ell q)) =
      IntervalOscillation.boundary v R := by
  have hs : IntegrableOn (Function.uncurry (integrand v R)) square planeMeasure := by
    change Integrable (Function.uncurry (integrand v R))
      (((volume:Measure ℝ).prod volume).restrict (band ×ˢ band))
    rw [← Measure.prod_restrict]
    exact hi
  have hF := integral_prod (Function.uncurry (integrand v R)) hi
  rw [Measure.prod_restrict] at hF
  change (1 / Real.pi^2) *
    (∫ p in band, ∫ q in band, Function.uncurry (integrand v R) (p,q)) = _
  rw [← hF]
  change (1 / Real.pi^2) *
    (∫ p in square, Function.uncurry (integrand v R) p ∂planeMeasure) = _
  rw [twice_upper _ hs (symmetric v R) (diagonal v R),triangle_coordinates _ hs]
  change (1 / Real.pi^2) *
    (2 * ∫ d in Ioo (0:ℝ) 2, ∫ q in Ioo (-1) (1-d), integrand v R (d+q) q) = _
  have hinner : (∫ d in Ioo (0:ℝ) 2, ∫ q in Ioo (-1) (1-d), integrand v R (d+q) q) =
      ∫ d in Ioo (0:ℝ) 2, Real.sin (R*d)/d * profile v d := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro d hd
    exact inner_integral v R hd.1 hd.2
  rw [hinner,extend_integral,IntervalOscillation.boundary]
  ring

#print axioms formula

end Continuum.ChordSquare
