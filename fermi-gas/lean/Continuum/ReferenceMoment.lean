module

public import Continuum.LogControl

/-!
# Recovering the thermal moment from the reference

A bounded comparison at scale one controls the difference of the
pairings at every larger scale. A coercive probe then recovers
the finite first moment of the measured spectrum. Only the
reference needs a moment hypothesis.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions
open Continuum.WarmComparison
open Continuum.MomentLimit
open Continuum.RayReference
namespace Continuum.ReferenceMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν ρ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {K M L R : ℝ} {τ : Measure (Sphere E)} [IsFiniteMeasure τ]

structure Template (μ ρ : Measure E) (K : ℝ) : Prop where
  mass : μ.real univ ≤ K
  reference : Envelope ρ K
  finite : Integrable (fun x : E => ‖x‖) ρ
  local_error : ∀ y, |deficit μ y - RayReference.model ρ y| ≤ K * ‖y‖^2

variable (a : Template μ ρ K)
include a

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem close : difference μ ρ (2*K) := by
  intro y
  have w := abs_sub_le (deficit μ y) (RayReference.model ρ y) (deficit ρ y)
  have v := (RayReference.ordinary ρ y).trans
    (mul_le_mul_of_nonneg_right a.reference.mass (sq_nonneg _))
  exact w.trans ((add_le_add (a.local_error y) v).trans_eq (by ring))

omit [FiniteDimensional ℝ E] in
theorem measured : Envelope μ (3*K) := by
  have w := a.reference.nonneg
  refine ⟨by positivity,a.mass.trans (by linarith),fun y => ?_⟩
  rcases le_total ‖y‖ 1 with u|u
  · have r := (le_abs_self _).trans (close a y)
    have t := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (norm_nonneg _) u (by norm_num : 2 ≠ 0))
      (show 0 ≤ 2*K by positivity)
    linarith only [r,a.reference.bound y,t]
  have q := (le_abs_self _).trans (cap μ y)
  linarith only [q,a.mass,w,mul_le_mul_of_nonneg_left u w]

omit [FiniteDimensional ℝ E] [IsFiniteMeasure ρ] [IsFiniteMeasure μ] [BorelSpace E] in
theorem model : Envelope ρ (3*K) := by
  have w := a.reference.nonneg
  exact ⟨by positivity,a.reference.mass.trans (by linarith),fun y => (a.reference.bound y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))⟩

omit [IsFiniteMeasure τ] in
theorem inherit_moment (n : Models ν τ M) {c r : ℝ}
    (p : FirstMoment.lower ν c r) : Integrable (fun x : E => ‖x‖) μ := by
  let C := constant E (3*K) (2*M)
  have h := (limit n a.finite).eventually (gt_mem_nhds (lt_add_one (moment ρ τ)))
  apply FirstMoment.finite (B := value μ ν 1 - value ρ ν 1 + (moment ρ τ+1) + C) p
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with L l z
  have q : difference μ ρ (3*K) := fun y =>
    (close a y).trans (mul_le_mul_of_nonneg_right
      (by linarith only [a.reference.nonneg]) (sq_nonneg _))
  have t := WarmComparison.compare (measured a) (model a) q (profile n) l zero_lt_one
  rw [one_mul,Real.one_rpow,div_one,abs_le] at t
  unfold C
  linarith only [t.1,z]

omit [IsFiniteMeasure τ] in
theorem valid (n : Models ν τ M) {c r : ℝ}
    (p : FirstMoment.lower ν c r) : ThermalPair.Match μ ρ (3*K) := by
  have w := a.reference.nonneg
  exact ⟨measured a,(model a).mass,inherit_moment a n p,a.finite,fun y =>
    (a.local_error y).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

end Continuum.ReferenceMoment
