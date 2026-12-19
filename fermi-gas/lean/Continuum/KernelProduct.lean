module

public import Continuum.FiniteKernel

/-!
# Adjoint and Gram kernels

The row of the Gram operator at x is the adjoint applied to the
column of the original operator at x. This avoids any choice of a
pointwise diagonal of an equivalence class.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap
open Continuum.HilbertRows Continuum.RowOperator
open Continuum.FiniteKernel
namespace Continuum.KernelProduct

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {k : Y → X → ℂ} {M : ℝ}

def flip (k : Y → X → ℂ) (x : X) (y : Y) := conj (k y x)

def product (ν : Measure Y) (k : Y → X → ℂ) (x z : X) :=
  ∫ y, conj (k y x) * k y z ∂ν

variable (μ ν) (h : Bounded k M)
include h

theorem reverse : Bounded (flip k) M := by
  refine ⟨?_,fun x y => by simpa [flip] using h.bound y x⟩
  exact Complex.continuous_conj.measurable.comp (h.measurable.comp measurable_swap)

theorem integrable (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    Integrable (Function.uncurry (fun x y => flip k x y * (conj (f x) * g y))) (μ.prod ν) := by
  have a : Integrable (fun x => conj (f x)) μ := by
    apply ((Lp.memLp f).integrable (by norm_num)).norm.mono'
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    exact ae_of_all _ fun _ => (RCLike.norm_conj _).le
  have b : Integrable g ν := (Lp.memLp g).integrable (by norm_num)
  exact (a.mul_prod b).bdd_mul (reverse h).measurable.aestronglyMeasurable
    (ae_of_all _ fun _ => (reverse h).bound ..)

theorem dual (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ⟪f,operator ν μ (reverse h) g⟫_ℂ = ⟪operator μ ν h f,g⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((integral_integral_swap (integrable μ ν h f g)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [apply_ae ν μ (reverse h) g] with x p
    rw [RCLike.inner_apply,p,pair,← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by ring
  · apply integral_congr_ae
    filter_upwards [apply_ae μ ν h f] with y p
    rw [RCLike.inner_apply,p,pair,← integral_conj,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by simp only [flip,map_mul]; ring

theorem adjoint_eq : adjoint (operator μ ν h) = operator ν μ (reverse h) := by
  refine ContinuousLinearMap.ext fun g => ext_inner_left ℂ fun f => ?_
  rw [adjoint_inner_right,dual]

def compression := (adjoint (operator μ ν h)).comp (operator μ ν h)

theorem symmetric : adjoint (compression μ ν h) = compression μ ν h := by
  rw [compression,adjoint_comp,adjoint_adjoint]

def gramRow (x : X) := adjoint (operator μ ν h) (row ν (reverse h) x)

theorem rows : Rows (compression μ ν h) (gramRow μ ν h) := by
  intro f
  rw [compression,comp_apply,adjoint_eq]
  filter_upwards [realizes (family ν μ (reverse h)) (operator μ ν h f)] with x v
  exact v.trans (adjoint_inner_left (operator μ ν h) f (row ν (reverse h) x)).symm

theorem representative (x : X) :
    gramRow μ ν h x =ᵐ[μ] fun z => conj (product ν k x z) := by
  rw [gramRow,adjoint_eq]
  filter_upwards [apply_ae ν μ (reverse h) (row ν (reverse h) x)] with z v
  rw [v,pair,product,← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [(row_finite ν (reverse h) x).coeFn_toLp] with y p
  rw [row,p]
  simp only [flip,map_mul,starRingEnd_self_apply,mul_comm]

theorem column_norm (x : X) : ‖gramRow μ ν h x‖^2 = energy μ (product ν k) x := by
  rw [← HilbertRows.square,energy]
  apply integral_congr_ae
  filter_upwards [representative μ ν h x] with z p
  rw [p,RCLike.norm_conj]

end Continuum.KernelProduct
