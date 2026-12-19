module

public import Continuum.SquareFTC

/-!
# A uniform error on the parameter square
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Continuum.SquareFTC
namespace Continuum.SquareAverage

def avg (f : ℝ × ℝ → ℂ) :=
  ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, f (u,v)

variable {f g : ℝ × ℝ → ℂ} {M : ℝ}

theorem integrable (h : ContinuousOn f (unit ×ˢ unit)) :
    IntegrableOn f (Ioc 0 1 ×ˢ Ioc 0 1) ((volume : Measure ℝ).prod volume) :=
  (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem product (h : ContinuousOn f (unit ×ˢ unit)) :
    avg f = ∫ p in Ioc 0 1 ×ˢ Ioc 0 1, f p ∂((volume : Measure ℝ).prod volume) := by
  simp only [avg,intervalIntegral.integral_of_le zero_le_one,setIntegral_prod _ (integrable h)]

theorem sub (h : ContinuousOn f (unit ×ˢ unit)) (k : ContinuousOn g (unit ×ˢ unit)) :
    avg (f-g) = avg f - avg g := by
  rw [product (h.sub k),product h,product k]
  exact integral_sub (integrable h) (integrable k)

theorem bound (b : ∀ u ∈ unit, ∀ v ∈ unit, ‖f (u,v)‖ ≤ M) : ‖avg f‖ ≤ M := by
  have one {w : ℝ → ℂ} (p : ∀ u ∈ unit, ‖w u‖ ≤ M) : ‖∫ u in (0:ℝ)..1, w u‖ ≤ M := by
    have r := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := (1:ℝ)) (f := w) (C := M)
      (by rw [uIoc_of_le zero_le_one]; exact fun u h => p _ (Ioc_subset_Icc_self h))
    simpa only [sub_zero,abs_one,mul_one] using r
  exact one fun u hu => one (b u hu)

theorem error (h : ContinuousOn f (unit ×ˢ unit)) (k : ContinuousOn g (unit ×ˢ unit))
    (p : ∀ u ∈ unit, ∀ v ∈ unit, ‖f (u,v) - g (u,v)‖ ≤ M) :
    ‖avg f - avg g‖ ≤ M := by
  rw [← sub h k]
  exact bound p

end Continuum.SquareAverage
