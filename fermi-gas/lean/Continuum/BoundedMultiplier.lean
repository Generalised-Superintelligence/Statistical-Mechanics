module

public import Continuum.Multipliers

/-!
# Almost everywhere bounded multiplication on a complex L² space
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace FourierTransform
open scoped ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Classical Pointwise
open Continuum.Multipliers (Acts)
open Continuum.FourierRows (phase wave)
open Metric
namespace Continuum.BoundedMultiplier

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M N : ℝ}
  {f g : Ω → ℂ} {A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

structure Bound (μ : Measure Ω) (f : Ω → ℂ) (M : ℝ) : Prop where
  positive : 0 ≤ M
  measurable : AEStronglyMeasurable f μ
  estimate : ∀ᵐ x ∂μ, ‖f x‖ ≤ M

theorem available (h : Bound μ f M) : ∃ A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, Acts A f := by
  have m (x : Lp ℂ 2 μ) : MemLp (fun p => f p * x p) 2 μ := by
    refine ((Lp.memLp x).norm.const_mul M).mono' (h.measurable.mul (Lp.aestronglyMeasurable x)) ?_
    filter_upwards [h.estimate] with p a
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right a (norm_nonneg _)
  let T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun x => (m x).toLp _
      map_add' := by
        intro x y
        apply Lp.ext
        refine ((m (x+y)).coeFn_toLp.trans ?_).trans (Lp.coeFn_add _ _).symm
        filter_upwards [(m x).coeFn_toLp,(m y).coeFn_toLp,Lp.coeFn_add x y] with p t u v
        simp only [Pi.add_apply,t,u,v,mul_add]
      map_smul' := by
        intro c x
        change _ = c • (m x).toLp _
        apply Lp.ext
        refine ((m (c • x)).coeFn_toLp.trans ?_).trans (Lp.coeFn_smul _ _).symm
        filter_upwards [(m x).coeFn_toLp,Lp.coeFn_smul c x] with p t u
        simp only [Pi.smul_apply,t,u,smul_eq_mul,mul_left_comm] }
  have q (x : Lp ℂ 2 μ) : ‖T x‖ ≤ M * ‖x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(m x).coeFn_toLp,h.estimate] with p j a
    change ‖(m x).toLp _ p‖ ≤ _
    rw [j,norm_mul]
    exact mul_le_mul_of_nonneg_right a (norm_nonneg _)
  exact ⟨T.mkContinuous M q,fun x => (m x).coeFn_toLp⟩

def op (μ : Measure Ω) (f : Ω → ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  if h : ∃ A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, Acts A f then h.choose else 0

theorem acts (h : Bound μ f M) : Acts (op μ f) f := by
  rw [op,dite_eq_left (available h)]
  exact (available h).choose_spec

theorem estimate (h : Bound μ f M) : ‖op μ f‖ ≤ M :=
  Multipliers.bound (acts h) h.positive h.estimate

theorem conjugate (h : Bound μ f M) : Bound μ (fun x => conj (f x)) M := by
  refine ⟨h.positive,Complex.continuous_conj.comp_aestronglyMeasurable h.measurable,?_⟩
  filter_upwards [h.estimate] with x a
  simpa only [RCLike.norm_conj] using a

theorem star (h : Bound μ f M) : Acts (adjoint (op μ f)) (fun x => conj (f x)) := by
  rw [Multipliers.duality (acts h) (acts (conjugate h))]
  exact acts (conjugate h)

theorem commute (h : Acts A f) (q : Acts B g) : A * B = B * A := by
  have e := Multipliers.product q h
  rw [mul_comm] at e
  exact Multipliers.unique (Multipliers.product h q) e

theorem mul (h : Bound μ f M) (q : Bound μ g N) :
    Bound μ (fun x => f x * g x) (M*N) := by
  refine ⟨mul_nonneg h.positive q.positive,h.measurable.mul q.measurable,?_⟩
  filter_upwards [h.estimate,q.estimate] with x u v
  rw [norm_mul]
  exact mul_le_mul u v (norm_nonneg _) h.positive

end Continuum.BoundedMultiplier
