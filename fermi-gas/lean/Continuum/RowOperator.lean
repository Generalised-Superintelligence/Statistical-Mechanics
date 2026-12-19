module

public import Continuum.HilbertRows

/-!
# Operators obtained by pairing with a square-integrable family

Measurability of the scalar pairings and a square-integrable majorant
suffice. Rows are unique as representatives of each pairing.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap
open Continuum.HilbertRows
namespace Continuum.RowOperator

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {k : Y → H} {g : Y → ℝ}

structure Family (ν : Measure Y) (k : Y → H) (g : Y → ℝ) : Prop where
  measurable : ∀ f : H, AEStronglyMeasurable (fun y => ⟪k y,f⟫_ℂ) ν
  majorant : ∀ y, ‖k y‖ ≤ g y
  finite : MemLp g 2 ν

variable (h : Family ν k g)
include h

theorem bound (f : H) (y : Y) : ‖⟪k y,f⟫_ℂ‖ ≤ ‖f‖ * ‖g y‖ := by
  refine (norm_inner_le_norm ..).trans ?_
  rw [mul_comm ‖f‖, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((h.majorant y).trans (le_abs_self _)) (norm_nonneg _)

theorem finite (f : H) : MemLp (fun y => ⟪k y,f⟫_ℂ) 2 ν := by
  apply (h.finite.norm.const_mul ‖f‖).mono' (h.measurable f)
  exact ae_of_all _ (bound h f)

def linear : H →ₗ[ℂ] Lp ℂ 2 ν where
  toFun f := (finite h f).toLp _
  map_add' f u := by
    apply Lp.ext
    refine ((finite h (f+u)).coeFn_toLp.trans ?_).trans (Lp.coeFn_add _ _).symm
    filter_upwards [(finite h f).coeFn_toLp,(finite h u).coeFn_toLp] with y v w
    simp only [Pi.add_apply,v,w,inner_add_right]
  map_smul' z f := by
    change _ = z • (finite h f).toLp _
    apply Lp.ext
    refine ((finite h (z • f)).coeFn_toLp.trans ?_).trans (Lp.coeFn_smul _ _).symm
    filter_upwards [(finite h f).coeFn_toLp] with y w
    simp only [Pi.smul_apply,w,inner_smul_right,smul_eq_mul]

theorem norm_bound (f : H) : ‖linear h f‖ ≤ ‖h.finite.toLp g‖ * ‖f‖ := by
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(finite h f).coeFn_toLp,h.finite.coeFn_toLp] with y z w
  change ‖(finite h f).toLp _ y‖ ≤ _
  rw [z,w]
  exact bound h f y

def op : H →L[ℂ] Lp ℂ 2 ν := (linear h).mkContinuous _ (norm_bound h)

theorem realizes : Rows (op h) k := fun f => (finite h f).coeFn_toLp

omit h in
theorem unique {A B : H →L[ℂ] Lp ℂ 2 ν} (a : Rows A k) (b : Rows B k) : A = B := by
  exact ContinuousLinearMap.ext fun f => Lp.ext ((a f).trans (b f).symm)

end Continuum.RowOperator
