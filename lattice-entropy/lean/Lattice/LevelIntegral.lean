module
public import Lattice.LevelIntegralDomain
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Lattice.Crystal Lattice.LevelBand
namespace Lattice.LevelIntegral

variable {d : Type*} [Fintype d]

local instance jacobianHaar : (volume : Measure (E d × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (E d)) (volume : Measure ℝ)

theorem swap_integral {f : E d → ℝ} {ε : ℝ} {H : E d × ℝ → E d × ℝ}
    (hf : Continuous f) (h : Swap f ε H) (F : E d → ℝ)
    (hF : Measurable F) (perF : Periodic F) (rangeF : ∀ x, F x ∈ Icc 0 1) :
    IntegrableOn (fun p => jacobian H p * F (H p).1) (cellBand f ε) ∧
      (∫ p in cellBand f ε, jacobian H p * F (H p).1) =
        ∫ p in cellBand f ε, F p.1 := by
  have hm := cell_measurable f hf ε
  have hd := cell_derivative h
  have hi := cell_injective h
  have hS : MeasurableSet (H '' cellBand f ε) :=
    measurable_image_of_fderivWithin hm hd hi
  have hsubset : H '' cellBand f ε ⊆ band f ε := by
    rintro p ⟨q, hq, rfl⟩
    exact swap_band h hq.2
  obtain ⟨hInt, hEq⟩ := periodic_integral hf h.periodic hS hsubset
    (fun p hp => image_unique h hp) F hF perF rangeF
  constructor
  · exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd hi
      (fun p => F p.1)).mp hInt
  · exact (integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hi
      (fun p => F p.1)).symm.trans hEq

end Lattice.LevelIntegral
