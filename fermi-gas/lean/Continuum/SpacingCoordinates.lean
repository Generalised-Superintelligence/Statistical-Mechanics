module

public import Continuum.LogisticDensity

/-!
# Spacing coordinates

Each addition of a previous coordinate preserves volume by translation
in the next variable. The ordering cone becomes the open positive
orthant. Integrating the base point first produces the spacing density.
-/

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal
open Continuum.LogisticLaw Continuum.ThresholdMinimum Continuum.LogisticDensity
open Continuum.SortThresholds
namespace Continuum.SpacingCoordinates

def walk (w : Four) : Four :=
  (w.1, w.1+w.2.1, w.1+w.2.1+w.2.2.1, w.1+w.2.1+w.2.2.1+w.2.2.2)

def sector := {z : Gaps | 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2}

def atZero (z : Gaps) := vector (walk (0,z))

def theta (z : Gaps) := ∫ t, product (walk (t,z))

theorem shift : MeasurePreserving walk volume volume := by
  have a : MeasurePreserving (fun w : Four => (w.1,w.1+w.2.1,w.2.2)) volume volume := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun x (y : Gaps) => (x+y.1,y.2)) (by unfold Function.uncurry; fun_prop)
        (ae_of_all _ fun x => ?_)
    exact ((measurePreserving_add_left volume x).prod
      (MeasurePreserving.id (volume : Measure (ℝ × ℝ)))).map_eq
  have b : MeasurePreserving (fun w : Gaps => (w.1,w.1+w.2.1,w.2.2)) volume volume := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun x (y : ℝ × ℝ) => (x+y.1,y.2)) (by unfold Function.uncurry; fun_prop)
        (ae_of_all _ fun x => ?_)
    exact ((measurePreserving_add_left volume x).prod
      (MeasurePreserving.id (volume : Measure ℝ))).map_eq
  have e := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (((MeasurePreserving.id (volume : Measure ℝ)).prod
      (measurePreserving_prod_add volume volume)).comp b)
  exact e.comp a

theorem order (t : ℝ) (z : Gaps) :
    vector (walk (t,z)) ∈ cone 4 ↔ z ∈ sector := by
  change StrictMono (vector (walk (t,z))) ↔ _
  rw [Fin.strictMono_iff_lt_succ]
  constructor
  · intro h
    have a : t < t+z.1 := h 0
    have b : t+z.1 < t+z.1+z.2.1 := h 1
    have c : t+z.1+z.2.1 < t+z.1+z.2.1+z.2.2 := h 2
    exact ⟨by linarith,by linarith,by linarith⟩
  rintro ⟨a,b,c⟩ i
  fin_cases i
  · exact lt_add_of_pos_right t a
  · exact lt_add_of_pos_right (t+z.1) b
  exact lt_add_of_pos_right (t+z.1+z.2.1) c

theorem coordinate (t : ℝ) (z : Gaps) (i : Fin 4) :
    vector (walk (t,z)) i = t + atZero z i := by
  fin_cases i <;> simp [atZero,walk,vector,add_assoc]

theorem measurable_sector : MeasurableSet sector := by
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)))

variable (f : (Fin 4 → ℝ) → ℝ)

def weighted (w : Four) := product w * f (vector w)

theorem formula (hf : Integrable f (iid (Fin 4))) :
    Integrable (weighted f) ∧ (∫ w, weighted f w) = ∫ x, f x ∂iid (Fin 4) := by
  have i := (transport.integrable_comp hf.aestronglyMeasurable).mpr hf
  have m : Measurable (fun w => ENNReal.ofReal (product w)) := by
    have d : Continuous density := by unfold density; fun_prop
    unfold product
    fun_prop
  have k : ∀ᵐ w : Four, ENNReal.ofReal (product w) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have j : (∫ w, (f ∘ vector) w ∂sample) = ∫ x, f x ∂iid (Fin 4) := by
    rw [← transport.map_eq,integral_map transport.measurable.aemeasurable
      (by rw [transport.map_eq]; exact hf.aestronglyMeasurable)]
    rfl
  rw [product_density,integrable_withDensity_iff_integrable_smul' m k] at i
  rw [product_density,integral_withDensity_eq_integral_toReal_smul m k] at j
  simp only [ENNReal.toReal_ofReal (product_nonneg _),smul_eq_mul,Function.comp_apply] at i j
  exact ⟨i,j⟩

theorem spacing (hf : Integrable f (iid (Fin 4)))
    (translation : ∀ t z, f (vector (walk (t,z))) = f (atZero z)) :
    IntegrableOn (fun z => theta z * f (atZero z)) sector ∧
    (∫ z in sector, theta z * f (atZero z)) = ∫ x in cone 4, f x ∂iid (Fin 4) := by
  let g := (cone 4).indicator f
  obtain ⟨i,j⟩ := formula g (hf.indicator measurable_cone)
  have r : Integrable (weighted g ∘ walk)
      ((volume : Measure ℝ).prod (volume : Measure Gaps)) :=
    (shift.integrable_comp i.aestronglyMeasurable).mpr i
  have a (z : Gaps) :
      (∫ t, (weighted g ∘ walk) (t,z)) =
      sector.indicator (fun y => theta y * f (atZero y)) z := by
    by_cases h : z ∈ sector
    · simp only [Function.comp_apply,weighted,g,indicator,order,h,ite_true,translation,
        integral_mul_const,theta]
    simp [Function.comp_apply,weighted,g,indicator,order,h]
  have b := r.integral_prod_right
  rw [funext a] at b
  refine ⟨(integrable_indicator_iff measurable_sector).mp b,?_⟩
  rw [← integral_indicator measurable_sector,← funext a,← integral_prod_symm _ r,
    ← integral_indicator measurable_cone,← j]
  have e := integral_map shift.measurable.aemeasurable
    (f := weighted g) (by rw [shift.map_eq]; exact i.aestronglyMeasurable)
  rw [shift.map_eq] at e
  exact e.symm

end Continuum.SpacingCoordinates
