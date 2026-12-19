module

public import Continuum.KernelProduct

/-!
# Trace of a compressed operator minus its square

We use convergence of the actual diagonal series in every Hilbert
basis. Both positive parts are summed separately before subtraction.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap
open Continuum.HilbertRows Continuum.RowOperator
open Continuum.FiniteKernel
open Continuum.KernelProduct
namespace Continuum.KernelTrace

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {k : Y → X → ℂ} {M : ℝ}

variable (μ ν) (h : Bounded k M)
include h

theorem measurable_product : Measurable (Function.uncurry (product ν k)) := by
  have t : Measurable (fun p : (X × X) × Y => conj (k p.2 p.1.1) * k p.2 p.1.2) :=
    (Complex.continuous_conj.measurable.comp
      (h.measurable.comp (measurable_snd.prodMk measurable_fst.fst))).mul
      (h.measurable.comp (measurable_snd.prodMk measurable_fst.snd))
  exact t.stronglyMeasurable.integral_prod_right'.measurable

theorem product_bound : Bounded (product ν k) (M^2 * ν.real univ) := by
  refine ⟨measurable_product ν h,fun x z => ?_⟩
  apply norm_integral_le_of_norm_le_const
  refine ae_of_all _ fun y => ?_
  rw [norm_mul,RCLike.norm_conj,sq]
  exact mul_le_mul (h.bound y x) (h.bound y z) (norm_nonneg _) ((norm_nonneg _).trans (h.bound y x))

theorem gram_integrable : Integrable (fun x => ‖gramRow μ ν h x‖^2) μ := by
  simp only [column_norm]
  exact energy_int μ μ (product_bound ν h)

variable [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))

theorem first :
    HasSum (fun i => ⟪b i, compression μ ν h (b i)⟫_ℂ)
      (Complex.ofReal (∫ y, energy μ k y ∂ν)) := by
  have w := HilbertRows.gram b (realizes (family μ ν h)) (row_int μ ν h)
  simp only [energy_eq] at w
  exact w

theorem second :
    HasSum (fun i => ⟪b i, (compression μ ν h ^ 2) (b i)⟫_ℂ)
      (Complex.ofReal (∫ x, energy μ (product ν k) x ∂μ)) := by
  have w := HilbertRows.gram b (rows μ ν h) (gram_integrable μ ν h)
  simp only [column_norm,symmetric] at w
  rw [sq]
  exact w

theorem difference :
    HasSum (fun i => ⟪b i, (compression μ ν h - compression μ ν h ^ 2) (b i)⟫_ℂ)
      (Complex.ofReal ((∫ y, energy μ k y ∂ν) - ∫ x, energy μ (product ν k) x ∂μ)) := by
  rw [Complex.ofReal_sub]
  exact ((first μ ν h b).sub (second μ ν h b)).congr_fun fun _ => by rw [sub_apply,inner_sub_right]

end Continuum.KernelTrace
