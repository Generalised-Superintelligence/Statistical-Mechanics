module

public import Continuum.RayReference

/-!
# Uniform crossover for spectra with a common local model

The reference deficit is allowed to depend on temperature in an
arbitrary way. Its agreement with the measured deficit is tested
before any spatial dilation. The moment subtracted from the
variance is that of the original spectrum.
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
namespace Continuum.ThermalPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν ρ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {K M L R : ℝ} {τ : Measure (Sphere E)} [IsFiniteMeasure τ]

structure Match (μ ρ : Measure E) (K : ℝ) : Prop where
  envelope : Envelope μ K
  mass : ρ.real univ ≤ K
  first : Integrable (fun x : E => ‖x‖) μ
  second : Integrable (fun x : E => ‖x‖) ρ
  local_error : ∀ y, |deficit μ y - RayReference.model ρ y| ≤ K * ‖y‖^2

def correction (ρ ν : Measure E) (τ : Measure (Sphere E)) (L : ℝ) :=
  evaluate ρ (error ν τ L)

def forecast (μ ρ ν : Measure E) (τ : Measure (Sphere E)) (L : ℝ) :=
  moment μ τ + correction ρ ν τ L

variable (a : Match μ ρ K)
include a

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [BorelSpace E] in
theorem ordinary : Envelope μ (2*K) := by
  have h := a.envelope
  have w := h.nonneg
  exact ⟨by positivity,h.mass.trans (by linarith),fun y => (h.bound y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))⟩

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem reference : Envelope ρ (2*K) := by
  have h := a.envelope
  have w := h.nonneg
  refine ⟨by positivity,a.mass.trans (by linarith),fun y => ?_⟩
  rcases le_total ‖y‖ 1 with u|u
  · apply le_trans (dominate ρ y)
    have r := (abs_le.mp (a.local_error y)).1
    have t := mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) u (by norm_num : 2 ≠ 0)) w
    linarith only [r,h.bound y,t]
  exact (le_abs_self _).trans ((cap ρ y).trans ((mul_le_mul_of_nonneg_left a.mass (by norm_num)).trans
    (le_mul_of_one_le_right (by positivity) u)))

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem difference : WarmComparison.difference μ ρ (2*K) := by
  intro y
  have q := abs_sub_le (deficit μ y) (RayReference.model ρ y) (deficit ρ y)
  have v := (RayReference.ordinary ρ y).trans (mul_le_mul_of_nonneg_right a.mass (sq_nonneg _))
  exact q.trans ((add_le_add (a.local_error y) v).trans_eq (by ring))

theorem estimate (n : Models ν τ M) (l : 1 ≤ L) :
    |value μ ν L - forecast μ ρ ν τ L| ≤
      (|constant E (2*K) (2*M)|+M*K)/L^(1/3:ℝ) := by
  have p := zero_lt_one.trans_le l
  have b := transfer n (ordinary a) (reference a) (difference a) a.first a.second p
  have c := restore_error n p a.second
  have s := n.nonneg
  have r := a.envelope.nonneg
  have w : M/L*ρ.real univ ≤ M*K / L^(1/3:ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left a.mass s)
      (by positivity) (Real.rpow_le_self_of_one_le l (by norm_num))
  rw [forecast,correction,← sub_sub,add_div]
  refine (abs_sub_le _ (value ρ ν L - moment ρ τ) _).trans (add_le_add
    (b.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))) ?_)
  rw [abs_sub_comm]
  exact c.trans w

omit a in
theorem uniform (K : ℝ) (n : Models ν τ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m r : Measure E) [IsFiniteMeasure m] [IsFiniteMeasure r],
      Match m r K → ∀ L : ℝ, 1 ≤ L →
      |value m ν L - forecast m r ν τ L| ≤ C / L^(1/3:ℝ) := by
  refine ⟨abs (|constant E (2*K) (2*M)|+M*K),abs_nonneg _,fun m r _ _ e L l => ?_⟩
  exact (estimate e n l).trans (div_le_div_of_nonneg_right (le_abs_self _)
    (Real.rpow_nonneg (zero_le_one.trans l) _))

end Continuum.ThermalPair
