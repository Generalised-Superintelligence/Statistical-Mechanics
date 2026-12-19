module

public import Continuum.RowOperator
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded kernels between finite measure spaces

A row in Hilbert space contains the complex conjugate of the
integral kernel. Its inner product with the input is the output
function before passing to equivalence classes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap
open Continuum.HilbertRows Continuum.RowOperator
namespace Continuum.FiniteKernel

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {k : Y → X → ℂ} {M : ℝ}

structure Bounded (k : Y → X → ℂ) (M : ℝ) : Prop where
  measurable : Measurable (Function.uncurry k)
  bound : ∀ y x, ‖k y x‖ ≤ M

def pair (μ : Measure X) (k : Y → X → ℂ) (f : Lp ℂ 2 μ) (y : Y) :=
  ∫ x, k y x * f x ∂μ

def energy (μ : Measure X) (k : Y → X → ℂ) (y : Y) :=
  ∫ x, ‖k y x‖^2 ∂μ

variable (μ ν) (h : Bounded k M)
include h

theorem section_m (y : Y) : Measurable (k y) :=
  h.measurable.comp (measurable_const.prodMk measurable_id)

theorem row_finite (y : Y) : MemLp (fun x => conj (k y x)) 2 μ := by
  have m := section_m h y
  apply MemLp.of_bound (by fun_prop) M
  exact ae_of_all _ fun x => by simpa using h.bound y x

def row (y : Y) := (row_finite μ h y).toLp _

theorem pairing (f : Lp ℂ 2 μ) (y : Y) : ⟪row μ h y,f⟫_ℂ = pair μ k f y := by
  rw [L2.inner_def,pair]
  apply integral_congr_ae
  filter_upwards [(row_finite μ h y).coeFn_toLp] with x p
  rw [row,p,RCLike.inner_apply,starRingEnd_self_apply,mul_comm]

theorem measurable_pair (f : Lp ℂ 2 μ) : Measurable (pair μ k f) :=
  (h.measurable.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem energy_eq (y : Y) : ‖row μ h y‖^2 = energy μ k y := by
  rw [← HilbertRows.square,energy]
  apply integral_congr_ae
  filter_upwards [(row_finite μ h y).coeFn_toLp] with x p
  simp only [row,p,RCLike.norm_conj]

theorem measurable_energy : Measurable (energy μ k) :=
  (h.measurable.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem estimate (y : Y) : energy μ k y ≤ μ.real univ * M^2 := by
  have m := (memLp_two_iff_integrable_sq_norm (row_finite μ h y).aestronglyMeasurable).mp (row_finite μ h y)
  simp only [RCLike.norm_conj] at m
  have w := integral_mono m (integrable_const (μ := μ) (M^2))
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (h.bound y x) 2)
  rwa [integral_const,smul_eq_mul] at w

theorem energy_int : Integrable (energy μ k) ν := by
  apply (integrable_const (μ := ν) (μ.real univ * M^2)).mono' (measurable_energy μ h).aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by rw [← energy_eq μ h y]; positivity)]
  exact estimate μ h y

theorem row_int : Integrable (fun y => ‖row μ h y‖^2) ν := by
  simp only [energy_eq]
  exact energy_int μ ν h

theorem family : Family ν (row μ h) (fun _ => Real.sqrt (μ.real univ * M^2)) := by
  refine ⟨fun f => ?_,fun y => ?_,memLp_const _⟩
  · simp only [pairing]
    exact (measurable_pair μ h f).aestronglyMeasurable
  apply Real.le_sqrt_of_sq_le
  rw [energy_eq]
  exact estimate μ h y

def operator := op (family μ ν h)

theorem apply_ae (f : Lp ℂ 2 μ) : operator μ ν h f =ᵐ[ν] pair μ k f := by
  filter_upwards [realizes (family μ ν h) f] with y p
  exact p.trans (pairing μ h f y)

theorem sum [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    HasSum (fun i => ‖operator μ ν h (b i)‖^2) (∫ y, energy μ k y ∂ν) := by
  have j := HilbertRows.sum b (realizes (family μ ν h)) (row_int μ ν h)
  simpa only [energy_eq,operator] using j

end Continuum.FiniteKernel
