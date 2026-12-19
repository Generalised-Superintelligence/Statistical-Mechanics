module

public import Continuum.AbsoluteCosine

/-!
# Recovering the boundary term in physical space

The Fourier first moment equals the direction integral of the
half mean square increment with the inverse-square kernel.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions
open Continuum.AbsoluteCosine
namespace Continuum.BoundaryMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν ρ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {K M L R : ℝ} {τ : Measure (Sphere E)} [IsFiniteMeasure τ]

def integral (τ : Measure (Sphere E)) (f : E → ℝ) :=
  ∫ u, (∫ t : ℝ, f (t • (u:E)) / (π*t^2)) ∂τ

variable (i : Integrable (fun x : E => ‖x‖) μ)
include i

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem scalar (u : Sphere E) : Integrable (fun x : E => |⟪(u:E),x⟫|) μ := by
  refine i.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_abs]
  exact projection u x

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem finite (u : Sphere E) :
    Integrable (Function.uncurry (fun (x : E) (t : ℝ) =>
      test ⟪(u:E),x⟫ 0 t)) (μ.prod volume) := by
  have m : Measurable (Function.uncurry (fun (x : E) (t : ℝ) => test ⟪(u:E),x⟫ 0 t)) := by
    unfold Function.uncurry test
    fun_prop
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x => AbsoluteCosine.integrable ⟪(u:E),x⟫ 0,?_⟩
  simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,
    abs_of_nonneg (AbsoluteCosine.nonneg _ _ _),AbsoluteCosine.formula]
  exact scalar i u

omit [FiniteDimensional ℝ E] in
theorem slice (u : Sphere E) :
    (∫ t : ℝ, deficit μ (t • (u:E)) / (π*t^2)) = ∫ x, |⟪(u:E),x⟫| ∂μ := by
  have v := integral_integral_swap (finite i u)
  simp only [AbsoluteCosine.formula] at v
  rw [v]
  simp only [deficit,cost,real_inner_smul_right,real_inner_comm _ (u:E),
    test,zero_pow (by norm_num : 2 ≠ 0),zero_add,integral_div]

theorem identity (τ : Measure (Sphere E)) [IsFiniteMeasure τ] :
    integral τ (deficit μ) = MomentLimit.moment μ τ := by
  have g : Integrable (Function.uncurry (fun (u : Sphere E) (x : E) => |⟪(u:E),x⟫|))
      (τ.prod μ) := by
    have m : Measurable (Function.uncurry (fun (u : Sphere E) (x : E) => |⟪(u:E),x⟫|)) := by
      apply Continuous.measurable
      unfold Function.uncurry
      fun_prop
    refine (integrable_prod_iff' m.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x => finite_width τ x,?_⟩
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_abs]
    exact RayReference.width_int τ i
  unfold integral
  simp only [slice i]
  exact integral_integral_swap g

end Continuum.BoundaryMoment
