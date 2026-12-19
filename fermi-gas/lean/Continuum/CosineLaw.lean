module

public import Continuum.ScaleSpectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two terms for the pairing of two spectra

If both translation deficits are Lipschitz with a quadratic error
from a homogeneous first variation, the rescaled pairing is a
logarithm plus a constant with error O(R^(-1/3)). The hypotheses
do not distinguish discrete spectra from continuous ones.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.HeatTransfer Continuum.BlurError Continuum.DampedPair
open Continuum.ScaleSpectrum Continuum.ScaleDifference
namespace Continuum.CosineLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b K L : ℝ}

def value (μ ν : Measure E) (R : ℝ) := R * pair μ ν R⁻¹

def cubic (μ ν : Measure E) (x : ℝ) := value μ ν (x^3)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem local_bound (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ScaleDifference.bounded (cubic μ ν) := by
  refine ⟨2^3 * (2 * ν.real Set.univ * μ.real Set.univ),fun x p q => ?_⟩
  have d := zero_lt_one.trans_le p
  rw [cubic,value,abs_mul,abs_of_pos (by positivity : 0 < x^3)]
  refine mul_le_mul (pow_le_pow_left₀ d.le q 3) ?_ (abs_nonneg _) (by norm_num)
  rw [pair,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact cap ν _)

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem identity (u : 1 ≤ a) (v : 1 ≤ b) (x : ℝ) :
    step (step (cubic μ ν) a) b x =
      x^3 * (pair (dilate μ (a^3)) (dilate ν (b^3)) (x⁻¹^3) -
        pair (dilate μ (a^3)) ν (x⁻¹^3) -
        (pair μ (dilate ν (b^3)) (x⁻¹^3) - pair μ ν (x⁻¹^3))) := by
  have t : 0 ≤ a^3 := pow_nonneg (zero_le_one.trans u) _
  have w : 0 ≤ b^3 := pow_nonneg (zero_le_one.trans v) _
  simp only [step,cubic,value,ScaleSpectrum.left _ _ t,ScaleSpectrum.right w,
    mul_pow,mul_inv,← inv_pow]
  rw [show x⁻¹^3*b⁻¹^3*a⁻¹^3 = x⁻¹^3*a⁻¹^3*b⁻¹^3 by ring]
  ring

variable (m : Profile μ K) (n : Profile ν L)
include m n

theorem mixed : ScaleDifference.mixed (cubic μ ν) := by
  intro a b u v
  have t : 1 ≤ a^3 := one_le_pow₀ u
  have w : 1 ≤ b^3 := one_le_pow₀ v
  let A := linearCost E K
  let B := linearCost E L
  let C := budget (dilate μ (a^3)) (2*L) A + budget μ (2*L) A + 2*(2*K)*B + 2*(2*K)*B
  refine ⟨C,fun x p => ?_⟩
  have z := zero_lt_one.trans_le p
  have h := mixed_bound (match_pair m t) (match_pair n w)
    (scaled_control m (zero_lt_one.trans_le t)) (control m)
    (scaled_control n (zero_lt_one.trans_le w)) (control n) (inv_pos.mpr z).le
  rw [identity u v,abs_mul,abs_of_pos (by positivity : 0 < x^3)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x^3)).trans (le_of_eq ?_)
  change x^3 * (C*x⁻¹^4) = C / x
  field_simp

theorem expansion :
    ∃ A B C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      |value μ ν R - (A*log R+B)| ≤ C / R^(1/3:ℝ) := by
  have h := mixed m n
  obtain ⟨K,d⟩ := h 2 2 (by norm_num) (by norm_num)
  obtain ⟨A,B,l⟩ := ScaleDifference.expansion h (local_bound μ ν) d
  have e : 0 ≤ K := by simpa using (abs_nonneg _).trans (d 1 le_rfl)
  refine ⟨A/3,B,4*K,by positivity,fun R p => ?_⟩
  have v := zero_lt_one.trans_le p
  have z := l _ (Real.one_le_rpow p (by norm_num : (0:ℝ) ≤ 1/3))
  rw [cubic,← Real.rpow_mul_natCast v.le,show (1/3:ℝ)*(↑(3:ℕ)) = 1 by norm_num,
    Real.rpow_one,Real.log_rpow v] at z
  rwa [show A/3*log R = A*(1/3*log R) by ring]

end Continuum.CosineLaw
