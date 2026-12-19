module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Basic

/-!
# Integrating two partial derivatives over a parameter square
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
namespace Continuum.SquareFTC

abbrev unit := Icc (0:ℝ) 1

theorem integrate {g : ℝ → ℂ} (h : ContinuousOn g unit) :
    IntervalIntegrable g volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

theorem ftc {f g : ℝ → ℂ} (d : ∀ x ∈ unit, HasDerivAt f (g x) x)
    (h : ContinuousOn g unit) : ∫ x in (0:ℝ)..1, g x = f 1 - f 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le zero_le_one]) (integrate h)

theorem swap {D : ℝ → ℝ → ℂ} (c : ContinuousOn D.uncurry (unit ×ˢ unit)) :
    ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, D t u =
      ∫ u in (0:ℝ)..1, ∫ t in (0:ℝ)..1, D t u := by
  apply intervalIntegral_intervalIntegral_swap
  rw [uIoc_of_le zero_le_one]
  exact (c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem rectangle {D f g : ℝ → ℝ → ℂ} (c : ContinuousOn D.uncurry (unit ×ˢ unit))
    (h : ∀ t ∈ unit, ∀ u ∈ unit, HasDerivAt (f t) (D t u) u)
    (k : ∀ u ∈ unit, ∀ t ∈ unit, HasDerivAt (g u) (D t u) t) :
    ∫ t in (0:ℝ)..1, f t 1 - f t 0 = ∫ u in (0:ℝ)..1, g u 1 - g u 0 := by
  refine Eq.trans ?_ ((swap c).trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact (ftc (h t ht) (c.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx => ⟨ht,hx⟩)).symm
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro u hu
    exact ftc (k u hu) (c.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx => ⟨hx,hu⟩)

end Continuum.SquareFTC
