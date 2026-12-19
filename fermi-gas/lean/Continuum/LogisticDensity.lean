module

public import Continuum.FourthIntegral

/-!
# Logistic density and the product measure in four coordinates
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal
open Continuum.LogisticLaw Continuum.ThresholdMinimum
namespace Continuum.LogisticDensity

def phi (x : ℝ) := ENNReal.ofReal (density x)

theorem measurable_phi : Measurable phi :=
  (show Continuous density by unfold density; fun_prop).measurable.ennreal_ofReal

theorem representation : law = volume.withDensity phi := by
  apply Measure.ext_of_Ioc
  intro a b h
  have d : Continuous density := by unfold density; fun_prop
  have e : IntegrableOn density (Ioc a b) := (d.intervalIntegrable a b).1
  have v : law.real (Ioc a b) = ∫ x in Ioc a b, density x := by
    rw [← intervalIntegral.integral_of_le h.le,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := sigmoid) (f' := density) (fun x _ => hasDerivAt_sigmoid x) (d.intervalIntegrable _ _),
      ← Ioi_sdiff_Ioi,measureReal_sdiff (Ioi_subset_Ioi h.le) measurableSet_Ioi,
      ThresholdMinimum.tail,ThresholdMinimum.tail,EdgeCancellation.profile,EdgeCancellation.profile,
      sigmoid_neg,sigmoid_neg]
    ring
  rw [withDensity_apply phi measurableSet_Ioc]
  unfold phi
  rw [← ofReal_integral_eq_lintegral_ofReal e (ae_of_all _ positive),← v,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

abbrev Gaps := ℝ × ℝ × ℝ
abbrev Four := ℝ × Gaps
abbrev sample := law.prod (law.prod (law.prod law))
def product (w : Four) := density w.1 * (density w.2.1 * (density w.2.2.1 * density w.2.2.2))

theorem product_nonneg (w : Four) : 0 ≤ product w :=
  mul_nonneg (positive _) (mul_nonneg (positive _) (mul_nonneg (positive _) (positive _)))

theorem product_density : sample = (volume : Measure Four).withDensity
    (fun w => ENNReal.ofReal (product w)) := by
  have a : Measurable (fun z : ℝ × ℝ => phi z.1 * phi z.2) :=
    (measurable_phi.comp measurable_fst).mul (measurable_phi.comp measurable_snd)
  have b : Measurable (fun z : Gaps => phi z.1 * (phi z.2.1 * phi z.2.2)) :=
    (measurable_phi.comp measurable_fst).mul (a.comp measurable_snd)
  rw [sample,representation,prod_withDensity measurable_phi measurable_phi,
    prod_withDensity measurable_phi a,prod_withDensity measurable_phi b]
  simp only [product,ENNReal.ofReal_mul (positive _),phi]
  rfl

def vector (w : Four) : Fin 4 → ℝ := ![w.1,w.2.1,w.2.2.1,w.2.2.2]

theorem cons {n : ℕ} :
    MeasurePreserving (fun q : ℝ × (Fin n → ℝ) =>
      Fin.cons (α := fun _ => ℝ) q.1 q.2) (law.prod (iid (Fin n))) (iid (Fin (n+1))) := by
  have h := (measurePreserving_piFinSuccAbove (n := n) (fun _ => law) 0).symm
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply] at h
  have e : (⇑(Fin.insertNthEquiv (fun _ : Fin (n+1) => ℝ) 0)) =
      (fun q : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) q.1 q.2) := by
    ext ⟨x,y⟩ i
    simp [Fin.insertNthEquiv]
  rw [e] at h
  exact h

theorem transport : MeasurePreserving vector sample (iid (Fin 4)) := by
  have a := (measurePreserving_piFinTwo (fun _ => law)).symm
  rw [MeasurableEquiv.piFinTwo_symm_apply] at a
  have b := (cons (n := 2)).comp ((MeasurePreserving.id law).prod a)
  have c := (cons (n := 3)).comp ((MeasurePreserving.id law).prod b)
  convert c using 1
  ext w i
  fin_cases i <;> rfl

end Continuum.LogisticDensity
