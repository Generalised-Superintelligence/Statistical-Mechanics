module

public import Continuum.MomentLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A finite measure for a singular ray integral

A ray with density g(t)/t² is encoded by a measure of density
g(t)/(1+t²). Reinstating the singular term has bounded cost
when the integrand vanishes quadratically.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions
open Continuum.WarmComparison
open Continuum.MomentLimit
namespace Continuum.RayReference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν ρ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {K M L R : ℝ} {τ : Measure (Sphere E)} [IsFiniteMeasure τ]

def extra (f : E → ℝ) (x : E) := f x / ‖x‖^2

def evaluate (ρ : Measure E) (f : E → ℝ) := ∫ x, (f x + extra f x) ∂ρ

def model (ρ : Measure E) (y : E) := evaluate ρ (fun x => cost x y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem divide {f : E → ℝ} (p : 0 ≤ K) (q : ∀ x, |f x| ≤ K*‖x‖^2) (x : E) :
    |extra f x| ≤ K := by
  rw [extra,abs_div,abs_of_nonneg (sq_nonneg ‖x‖)]
  by_cases h : x = 0
  · simpa [h] using p
  exact (div_le_iff₀ (by positivity : 0 < ‖x‖^2)).mpr (q x)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem restore {f : E → ℝ} (v : Integrable f ρ) (m : Measurable f)
    (p : 0 ≤ K) (q : ∀ x, |f x| ≤ K*‖x‖^2) :
    |evaluate ρ f - ∫ x, f x ∂ρ| ≤ K * ρ.real univ := by
  have i : Integrable (extra f) ρ := Cosine.bounded (by unfold extra; fun_prop) (divide p q)
  rw [evaluate,integral_add v i,add_sub_cancel_left,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact divide p q x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem quadratic (y x : E) : |cost x y| ≤ ‖y‖^2 * ‖x‖^2 := by
  rw [cost,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  have b := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs,mul_pow] at b
  nlinarith only [b,sq_nonneg ⟪x,y⟫,one_sub_sq_div_two_le_cos (x := ⟪x,y⟫)]

omit [FiniteDimensional ℝ E] in
theorem ordinary (ρ : Measure E) [IsFiniteMeasure ρ] (y : E) :
    |model ρ y - deficit ρ y| ≤ ρ.real univ * ‖y‖^2 := by
  rw [mul_comm]
  exact restore (Cosine.finite ρ y) (by unfold cost; fun_prop) (sq_nonneg _) (quadratic y)

omit [FiniteDimensional ℝ E] in
theorem dominate (ρ : Measure E) [IsFiniteMeasure ρ] (y : E) :
    deficit ρ y ≤ model ρ y := by
  have a : Integrable (extra (fun x => cost x y)) ρ :=
    Cosine.bounded (by unfold extra cost; fun_prop) (divide (sq_nonneg _) (quadratic y))
  refine integral_mono (Cosine.finite ρ y) ((Cosine.finite ρ y).add a) fun x => ?_
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _))

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem width_int (τ : Measure (Sphere E)) [IsFiniteMeasure τ]
    (i : Integrable (fun x : E => ‖x‖) μ) : Integrable (width τ) μ := by
  refine (i.const_mul (τ.real univ)).mono' (width_continuous τ).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [width,mul_comm]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs,abs_abs]
    exact projection u x)

omit [FiniteDimensional ℝ E] in
theorem integral_error (ν : Measure E) [IsFiniteMeasure ν]
    (τ : Measure (Sphere E)) [IsFiniteMeasure τ] (L : ℝ)
    (i : Integrable (fun x : E => ‖x‖) μ) :
    Integrable (error ν τ L) μ ∧ (∫ x, error ν τ L x ∂μ) = value μ ν L - moment μ τ := by
  have a := (Cosine.integral μ ν L⁻¹).const_mul L
  have b := width_int τ i
  refine ⟨a.sub b,?_⟩
  unfold error
  rw [integral_sub a b,integral_const_mul]
  rfl

omit [FiniteDimensional ℝ E] in
theorem restore_error (n : Models ν τ M) (l : 0 < L)
    (i : Integrable (fun x : E => ‖x‖) ρ) :
    |evaluate ρ (error ν τ L) - (value ρ ν L - moment ρ τ)| ≤ M/L * ρ.real univ := by
  obtain ⟨v,w⟩ := integral_error ν τ L i
  rw [← w]
  apply restore v _ (div_nonneg n.nonneg l.le) (MomentLimit.bound n l)
  exact ((continuous_const.mul ((Cosine.limit ν).comp (continuous_const.smul continuous_id))).sub
    (width_continuous τ)).measurable

end Continuum.RayReference
