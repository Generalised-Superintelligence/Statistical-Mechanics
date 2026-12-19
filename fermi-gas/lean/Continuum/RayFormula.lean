module

public import Continuum.ThermalRays

/-!
# Integration against the ray reference

The Cauchy density cancels after restoring the singular term.
Both the local test in momentum and the correction on the spatial
cut use the same one-dimensional multiplier.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions
open Continuum.WarmComparison Continuum.ReferenceMoment
open Continuum.ThermalRays Continuum.RayReference
namespace Continuum.RayFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]
variable (σ : Measure X) [IsFiniteMeasure σ] (q : Data X E)

def action (f : E → ℝ) (u : X) :=
  ∫ t : ℝ, q.weight (u,t) * f (t • q.direction u) / (π * t^2)

def gap (w : ℝ → ℝ) (y : ℝ) := ∫ t : ℝ, w t * (1-cos (t*y)) / (π*t^2)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem cancel (f : E → ℝ) (u : X) :
    (∫ t, q.weight (u,t) * (f (line q (u,t)) + extra f (line q (u,t))) ∂CauchyRay.law) =
      action q f u := by
  rw [CauchyRay.formula,action]
  apply integral_congr_ae
  have z : ∀ᵐ t : ℝ, t ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [z] with t p
  change t ≠ 0 at p
  rw [extra,line_norm,smul_eq_mul,CauchyRay.pdf]
  simp only [sq_abs,line]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
theorem evaluate_eq {f : E → ℝ} {K : ℝ} (m : Measurable f)
    (i : Integrable f (rays σ q)) (p : 0 ≤ K) (b : ∀ x, |f x| ≤ K*‖x‖^2) :
    evaluate (rays σ q) f = ∫ u, action q f u ∂σ := by
  have w : Measurable (fun x => f x + extra f x) := by unfold extra; fun_prop
  have j : Integrable (extra f) (rays σ q) :=
    Cosine.bounded (by unfold extra; fun_prop) (divide p b)
  have a := (integrate σ q w).mp (i.add j)
  rw [evaluate,ThermalRays.image σ q w,integral_prod _ a]
  exact integral_congr_ae (ae_of_all _ fun u => cancel q f u)

omit [FiniteDimensional ℝ E] in
theorem transform (y : E) :
    RayReference.model (rays σ q) y =
      ∫ u, gap (fun t => q.weight (u,t)) ⟪q.direction u,y⟫ ∂σ := by
  rw [RayReference.model,evaluate_eq σ q (by unfold cost; fun_prop) (Cosine.finite _ y)
    (sq_nonneg _) (quadratic y)]
  simp only [action,cost,real_inner_smul_left,gap]

variable {ν : Measure E} [IsFiniteMeasure ν] {τ : Measure (Sphere E)} [IsFiniteMeasure τ]
  {L M : ℝ}

omit [FiniteDimensional ℝ E] in
theorem formula (n : Models ν τ M) (p : 0 < L) :
    ThermalPair.correction (rays σ q) ν τ L =
      ∫ u, action q (MomentLimit.error ν τ L) u ∂σ := by
  apply evaluate_eq σ q _ (integral_error ν τ L (first σ q)).1
    (div_nonneg n.nonneg p.le) (MomentLimit.bound n p)
  exact ((continuous_const.mul ((Cosine.limit ν).comp (continuous_const.smul continuous_id))).sub
    (width_continuous τ)).measurable

end Continuum.RayFormula
