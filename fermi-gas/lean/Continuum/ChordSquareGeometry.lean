module

public import Continuum.OffBandLog
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Diagonal coordinates on a bounded square

A symmetric function vanishing on the diagonal reduces to twice its
upper triangle. A measure-preserving shear gives the separation d and
the left coordinate q.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical
open Continuum.OffBandLog (band)

namespace Continuum.ChordSquare

def square : Set (ℝ × ℝ) := band ×ˢ band
def upper : Set (ℝ × ℝ) := square ∩ {p | p.2 < p.1}
def lower : Set (ℝ × ℝ) := square ∩ {p | p.1 < p.2}
def planeMeasure : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

theorem band_measurable : MeasurableSet band := measurableSet_Ioo
theorem square_measurable : MeasurableSet square := band_measurable.prod band_measurable
theorem upper_measurable : MeasurableSet upper :=
  square_measurable.inter (measurableSet_lt measurable_snd measurable_fst)
theorem lower_measurable : MeasurableSet lower :=
  square_measurable.inter (measurableSet_lt measurable_fst measurable_snd)

theorem twice_upper (F : ℝ × ℝ → ℝ) (hi : IntegrableOn F square planeMeasure)
    (hs : ∀ p, F p.swap = F p) (hd : ∀ x, F (x,x) = 0) :
    (∫ p in square, F p ∂planeMeasure) = 2 * ∫ p in upper, F p ∂planeMeasure := by
  have hu : Integrable (upper.indicator F) planeMeasure :=
    (hi.mono_set inter_subset_left).integrable_indicator upper_measurable
  have hl : Integrable (lower.indicator F) planeMeasure :=
    (hi.mono_set inter_subset_left).integrable_indicator lower_measurable
  have he : square.indicator F = fun p => upper.indicator F p + lower.indicator F p := by
    ext p
    by_cases hp : p ∈ square
    · rcases lt_trichotomy p.1 p.2 with h | h | h
      · have hl : p ∈ lower := ⟨hp,h⟩
        have hu : p ∉ upper := fun g => (not_lt_of_ge h.le) g.2
        rw [indicator_of_mem hp,indicator_of_notMem hu,indicator_of_mem hl,zero_add]
      · have hu : p ∉ upper := fun g => (not_lt_of_ge h.le) g.2
        have hl : p ∉ lower := fun g => (not_lt_of_ge h.ge) g.2
        rw [indicator_of_mem hp,indicator_of_notMem hu,indicator_of_notMem hl,zero_add]
        exact hd p.1 ▸ congrArg F (Prod.ext rfl h.symm)
      · have hu : p ∈ upper := ⟨hp,h⟩
        have hl : p ∉ lower := fun g => (not_lt_of_ge h.le) g.2
        rw [indicator_of_mem hp,indicator_of_mem hu,indicator_of_notMem hl,add_zero]
    · have hu : p ∉ upper := fun h => hp h.1
      have hl : p ∉ lower := fun h => hp h.1
      rw [indicator_of_notMem hp,indicator_of_notMem hu,indicator_of_notMem hl,zero_add]
  rw [← integral_indicator square_measurable,he,integral_add hu hl]
  have sw (p : ℝ × ℝ) : p.swap ∈ upper ↔ p ∈ lower := by
    simp only [upper,square,lower,mem_inter_iff,mem_prod,mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap]
    tauto
  have hw : (∫ p, upper.indicator F p.swap ∂planeMeasure) =
      ∫ p, lower.indicator F p ∂planeMeasure := by
    apply integral_congr_ae
    apply ae_of_all planeMeasure
    intro p
    dsimp only
    by_cases h : p ∈ lower
    · rw [indicator_of_mem h, indicator_of_mem ((sw p).2 h), hs]
    · rw [indicator_of_notMem h,indicator_of_notMem (fun k => h ((sw p).1 k))]
  have hv : (∫ p, upper.indicator F p.swap ∂planeMeasure) =
      ∫ p, upper.indicator F p ∂planeMeasure := integral_prod_swap (upper.indicator F)
  rw [← hw,hv,integral_indicator upper_measurable,two_mul]

def shear : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toEquiv :=
    { toFun := fun p => (p.1+p.2,p.2)
      invFun := fun p => (p.1-p.2,p.2)
      left_inv := by rintro ⟨d,q⟩; simp
      right_inv := by rintro ⟨p,q⟩; simp }
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd

theorem shear_preserving : MeasurePreserving shear planeMeasure planeMeasure :=
  measurePreserving_add_prod volume volume

def separated : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0:ℝ) 2 ∧ p.2 ∈ Ioo (-1) (1-p.1)}

theorem shear_upper (p : ℝ × ℝ) : shear p ∈ upper ↔ p ∈ separated := by
  change ((-1 < p.1+p.2 ∧ p.1+p.2 < 1) ∧ (-1 < p.2 ∧ p.2 < 1)) ∧ p.2 < p.1+p.2
    ↔ (0 < p.1 ∧ p.1 < 2) ∧ (-1 < p.2 ∧ p.2 < 1-p.1)
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,h5⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨h3,by linarith⟩⟩
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨h3,by linarith⟩⟩,by linarith⟩

theorem separated_measurable : MeasurableSet separated :=
  (show separated = shear ⁻¹' upper by ext x; exact (shear_upper x).symm) ▸
    upper_measurable.preimage shear.measurable

/-- Changing variables on the triangle uses a volume-preserving shear
and Fubini, retaining the exact open bounds. -/
theorem triangle_coordinates (F : ℝ × ℝ → ℝ) (hi : IntegrableOn F square planeMeasure) :
    (∫ p in upper, F p ∂planeMeasure) =
      ∫ d in Ioo (0:ℝ) 2, ∫ q in Ioo (-1) (1-d), F (d+q,q) := by
  have h : Integrable (upper.indicator F) planeMeasure :=
    (hi.mono_set inter_subset_left).integrable_indicator upper_measurable
  have hi' := shear_preserving.integrable_comp_of_integrable h
  rw [← integral_indicator upper_measurable, ← shear_preserving.integral_comp' (upper.indicator F)]
  change (∫ p, (upper.indicator F ∘ ⇑shear) p ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod _ hi']
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  apply ae_of_all (volume : Measure ℝ)
  intro d
  by_cases hd : d ∈ Ioo (0:ℝ) 2
  · rw [indicator_of_mem hd,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply ae_of_all (volume : Measure ℝ)
    intro q
    change upper.indicator F (shear (d,q)) = (Ioo (-1:ℝ) (1-d)).indicator
      (fun q => F (d+q,q)) q
    have hmem : shear (d,q) ∈ upper ↔ q ∈ Ioo (-1) (1-d) :=
      (shear_upper (d,q)).trans (by simp [separated,hd.1,hd.2])
    by_cases hq : q ∈ Ioo (-1) (1-d)
    · rw [indicator_of_mem hq,indicator_of_mem (hmem.mpr hq)]
      rfl
    · rw [indicator_of_notMem hq, indicator_of_notMem (fun b => hq (hmem.mp b))]
  · rw [indicator_of_notMem hd]
    have he : ∀ q : ℝ, shear (d,q) ∉ upper := fun q b => hd ((shear_upper (d,q)).mp b).1
    calc
      _ = ∫ _ : ℝ, (0:ℝ) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun q => indicator_of_notMem (he q) _)
      _ = _ := by rw [integral_zero]

#print axioms twice_upper
#print axioms triangle_coordinates

end Continuum.ChordSquare
