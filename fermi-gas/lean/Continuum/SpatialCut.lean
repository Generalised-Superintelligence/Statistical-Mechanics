module

public import Continuum.BoundedMultiplier
public import Continuum.FourierReflection

/-!
# Orthogonal compression by measurable sets
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.ZeroExtension (mark)
open Continuum.FourierRows (phase wave)
open Metric
open Continuum.WholeSpace (Full translate reflect angular frequency modulate)
open Continuum.BoundedMultiplier (op Bound)
namespace Continuum.SpatialCut

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

def cut (U : Set E) : Full E →L[ℂ] Full E := op volume (mark U)

theorem bounded (u : MeasurableSet U) : Bound volume (mark U) 1 := by
  refine ⟨zero_le_one,(measurable_const.indicator u).aestronglyMeasurable,
    ae_of_all _ fun x => ?_⟩
  by_cases a : x ∈ U <;> simp [mark,a]

theorem acts (u : MeasurableSet U) : Acts (cut U) (mark U) :=
  BoundedMultiplier.acts (bounded u)

theorem apply (u : MeasurableSet U) (f : Full E) :
    cut U f =ᵐ[volume] U.indicator (⇑f) := by
  filter_upwards [acts u f] with x h
  by_cases a : x ∈ U <;> simp [h,mark,a]

theorem bound (u : MeasurableSet U) : ‖cut U‖ ≤ 1 := BoundedMultiplier.estimate (bounded u)

theorem norm (u : MeasurableSet U) (f : Full E) : ‖cut U f‖ ≤ ‖f‖ :=
  (cut U).le_of_opNorm_le (bound u) _ |>.trans (one_mul _).le

theorem symmetric (u : MeasurableSet U) : adjoint (cut U) = cut U := by
  apply Multipliers.duality (acts u)
  refine Multipliers.congr (acts u) (ae_of_all _ fun x => ?_)
  by_cases a : x ∈ U <;> simp [mark,a]

theorem idempotent (u : MeasurableSet U) (f : Full E) : cut U (cut U f) = cut U f := by
  apply Lp.ext
  filter_upwards [apply u f,apply u (cut U f)] with x a b
  by_cases v : x ∈ U <;> simp [b,a,v]

theorem complement (u : MeasurableSet U) (f : Full E) : cut Uᶜ f = f - cut U f := by
  apply Lp.ext
  filter_upwards [apply u f,apply u.compl f,Lp.coeFn_sub f (cut U f)] with x a b c
  rw [c,Pi.sub_apply]
  by_cases v : x ∈ U <;> simp [b,a,v]

theorem energy (u : MeasurableSet U) (f : Full E) :
    ‖cut U f‖^2 = ∫ x in U, ‖f x‖^2 := by
  rw [← HilbertRows.square,← integral_indicator u]
  apply integral_congr_ae
  filter_upwards [apply u f] with x a
  by_cases v : x ∈ U <;> simp [a,v]

theorem split (u : MeasurableSet U) (f : Full E) :
    ‖cut U f‖^2 + ‖cut Uᶜ f‖^2 = ‖f‖^2 := by
  rw [energy u,energy u.compl,integral_add_compl u, HilbertRows.square]
  exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

theorem extension (u : MeasurableSet U) :
    ZeroExtension.pad volume U ∘L ZeroExtension.restrict volume U = cut U := by
  have h := ZeroExtension.mask volume u
  rw [show adjoint (ZeroExtension.pad volume U) = ZeroExtension.restrict volume U from
    adjoint_adjoint _] at h
  exact Multipliers.unique h (acts u)

end Continuum.SpatialCut
