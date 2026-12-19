module

public import Lattice.LevelVolumeTransform
public import Lattice.LevelIntegral

/-! The complete normalized volume identity for the regular level band. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical ENNReal
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelVolume

variable {d : Type*} [Fintype d] {f : E d → ℝ} {ε : ℝ} {H : E d × ℝ → E d × ℝ}

omit [Fintype d] in
theorem domain_eq (f : E d → ℝ) (ε : ℝ) :
    domain f ε = LevelIntegral.cellBand f ε := by
  ext p
  simp only [domain,mem_prod,baseSet,mem_ofPred_eq,LevelIntegral.cellBand,band,mem_Ioo]
  rw [← abs_lt]
  tauto

theorem integral_outside (g F : UnitAddTorus d → ℝ) (ε : ℝ) :
    (∫ z, F z ∂LevelDefs.outside g ε) =
      (∫ z in {z | |g z| < ε}ᶜ, F z)/2 := by
  have eq : {z | ε ≤ |g z|} = {z | |g z| < ε}ᶜ := by ext z; simp [not_lt]
  rw [LevelDefs.outside,eq,integral_smul_measure,ENNReal.toReal_inv]
  norm_num [smul_eq_mul,div_eq_inv_mul]

/-- The measure of the exterior and the normalized level coordinates
sum exactly to half the original torus volume on every bounded
measurable test. -/
theorem chart_volume {g : UnitAddTorus d → ℝ} (hg : Measurable g)
    (hf : Continuous (g ∘ Angular.wrap)) (h : Swap (g ∘ Angular.wrap) ε H)
    {v : carrier (g ∘ Angular.wrap) ε → ℝ} (mv : Measurable v) (hv : ∀ x, 0 < v x)
    (F : UnitAddTorus d → ℝ) (mF : Measurable F) (rangeF : ∀ z, F z ∈ Icc 0 1) :
    Integrable (fun x => ∫ s, LevelDefs.jac H v x s*F (LevelDefs.point H x s)) (sigma H v) ∧
      (∫ z, F z)/2 = (∫ z, F z ∂LevelDefs.outside g ε) +
        ∫ x, ∫ s, LevelDefs.jac H v x s*F (LevelDefs.point H x s) ∂volume ∂sigma H v := by
  have perF : Periodic (F ∘ Angular.wrap) := fun x n => by
    simp only [Function.comp_apply,wrap_periodic]
  obtain ⟨hi,hs⟩ := LevelIntegral.swap_integral hf h (F ∘ Angular.wrap)
    (mF.comp measurable_wrap) perF (fun x => rangeF _)
  rw [← domain_eq] at hi hs
  have hi' : IntegrableOn (fun p : E d × ℝ => jacobian H p*F (Angular.wrap (H p).1))
      (domain (g ∘ Angular.wrap) ε) := hi
  have hs' : (∫ p in domain (g ∘ Angular.wrap) ε, jacobian H p*F (Angular.wrap (H p).1)) =
      ∫ p in domain (g ∘ Angular.wrap) ε, F (Angular.wrap p.1) := hs
  obtain ⟨hint,he⟩ := transformed h hf mv hv F hi'
  rw [hs',integral_source F h.positive,integral_base g F hg] at he
  have he' : (∫ x, slice H v F x ∂sigma H v) = (∫ z in {z | |g z| < ε}, F z)/2 := by
    rw [he]
    have hp : ε ≠ 0 := h.positive.ne'
    field_simp [hp]
    ring
  have hB : MeasurableSet {z : UnitAddTorus d | |g z| < ε} :=
    measurableSet_lt (by simpa only [Real.norm_eq_abs] using hg.norm) measurable_const
  have hFi : Integrable F (volume : Measure (UnitAddTorus d)) :=
    (integrable_const (1:ℝ)).mono' mF.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (rangeF z).1]; exact (rangeF z).2)
  have split := integral_add_compl hB hFi
  refine ⟨hint,?_⟩
  change (∫ z, F z)/2 =
    (∫ z, F z ∂LevelDefs.outside g ε) + ∫ x, slice H v F x ∂sigma H v
  rw [integral_outside,he']
  linarith

#print axioms chart_volume

end Lattice.LevelVolume
