module

public import Continuum.RayFormula
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The thermal multiplier

If the normal speed is v and the temperature is T, the frequency
window is the square of x/sinh x at x = π T t/v. Our convention
at the single point t = 0 has no effect on the ray integral.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions
open Continuum.WarmComparison Continuum.ReferenceMoment
open Continuum.ThermalRays Continuum.RayReference
namespace Continuum.SinhWindow

def weight (x : ℝ) := (x / Real.sinh x)^2
def kernel (a t : ℝ) := (a/Real.sinh (a*t))^2

theorem even (x : ℝ) : weight (-x) = weight x := by simp [weight]

theorem range (x : ℝ) : weight x ∈ Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  rw [weight,← sq_abs]
  apply pow_le_one₀ (abs_nonneg _)
  rw [abs_div,Real.abs_sinh]
  by_cases p : x = 0
  · simp [p]
  exact div_le_one_of_le₀ (Real.self_le_sinh_iff.mpr (abs_nonneg _))
    (Real.sinh_nonneg_iff.mpr (abs_nonneg _))

theorem decay (x : ℝ) : weight x * |x| ≤ 2 := by
  have q : x^2 ≤ 2*|Real.sinh x| := by
    rw [Real.abs_sinh,show |x| = 2*(|x|/2) by ring,Real.sinh_two_mul]
    have v := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ |x|/2)
    have r := mul_le_mul v (v.trans (Real.sinh_lt_cosh _).le)
      (by positivity) (Real.sinh_nonneg_iff.mpr (by positivity))
    nlinarith only [r,sq_abs x]
  have b : |x| ≤ |Real.sinh x| := by rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  by_cases p : Real.sinh x = 0
  · simp [weight,p]
  rw [weight,div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_ne_zero p)]
  exact (mul_le_mul q b (abs_nonneg _) (by positivity)).trans_eq (by rw [mul_assoc,← sq,sq_abs])

theorem identity (a t : ℝ) : weight (a*t) / (π * t^2) = π⁻¹ * kernel a t := by
  by_cases p : t = 0
  · simp [p,kernel]
  rw [weight,kernel,div_pow,div_pow,mul_pow]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]

structure Surface (X E : Type*) [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E] where
  normal : X → E
  meas : Measurable normal
  unit : ∀ u, ‖normal u‖ = 1
  speed : X → ℝ
  valid : Measurable speed
  positive : ∀ u, 0 < speed u
  bounded : ∃ V, ∀ u, speed u ≤ V

variable (s : Surface X E) {T : ℝ}

def rate (T : ℝ) (u : X) := π*T/s.speed u

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem rate_pos (p : 0 < T) (u : X) : 0 < rate s T u :=
  div_pos (mul_pos pi_pos p) (s.positive u)

def data (p : 0 < T) : Data X E where
  direction := s.normal
  normal := s.meas
  norm := s.unit
  weight z := weight (rate s T z.1*z.2)
  meas := by
    have v := s.valid
    unfold weight rate
    fun_prop
  range _ := range _
  decay := by
    obtain ⟨V,h⟩ := s.bounded
    refine ⟨2*V/(π*T),fun ⟨u,t⟩ => ?_⟩
    have r := rate_pos s p u
    have v := decay (rate s T u*t)
    rw [abs_mul,abs_of_pos r,mul_left_comm] at v
    apply le_trans ((le_div_iff₀' r).mpr v)
    rw [rate,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h u) (by norm_num))
      (by positivity)

end Continuum.SinhWindow
