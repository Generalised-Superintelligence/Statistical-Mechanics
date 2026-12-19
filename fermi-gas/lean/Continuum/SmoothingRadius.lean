module

public import Continuum.SmoothFamily

/-!
# Choosing a smoothing radius below the translation scale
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
open Continuum.SpatialCut (cut)
open Continuum.FrequencyCut (band moved)
open Continuum.BandSupport (InBand)
open scoped ENNReal
open Continuum.BallMean (smooth mass)
open Continuum.Rates (Scale Poly Rapid)
open Continuum.SmoothFamily (Movable)
namespace Continuum.SmoothingRadius

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

def diagonal (b : Scale) (i : ℕ) := b i ^ (-(i:ℝ))

theorem positive (b : Scale) (i : ℕ) : 0 < diagonal b i :=
  Real.rpow_pos_of_pos (b.pos i) _

theorem decay (b : Scale) : Rapid b (diagonal b) := by
  intro s
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-s))]
    with i h
  rw [Real.norm_of_nonneg (positive b i).le]
  exact Real.rpow_le_rpow_of_exponent_le (b.one _) (neg_le.mp h)

theorem majorant (b : Scale) (k : Rapid b p) :
    ∃ q : ℕ → ℝ, Rapid b q ∧ ∀ i, 0 < q i ∧ p i ≤ q i := by
  refine ⟨_,k.norm.add (decay b),fun i => ⟨add_pos_of_nonneg_of_pos (norm_nonneg _)
    (positive _ _),?_⟩⟩
  exact (le_abs_self _).trans (le_add_of_nonneg_right (positive _ _).le)

theorem choose (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : Rapid b p) (a : ∀ i, 0 ≤ p i) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Rapid b r ∧
      Rapid b (fun i => (Real.sqrt (mass E (r i)))⁻¹*p i) := by
  obtain ⟨q,t,l⟩ := majorant b k
  let d := Module.finrank ℝ E
  let r (i : ℕ) := q i ^ ((d:ℝ)+1)⁻¹
  have q₀ (i : ℕ) := (l i).1
  have h (i : ℕ) : 0 < r i := Real.rpow_pos_of_pos (q₀ i) _
  have j : Rapid b r := t.rpow (Eventually.of_forall fun i => (q₀ i).le) (by positivity)
  refine ⟨r,h,j,?_⟩
  have z := BallMean.positive E zero_lt_one
  apply (((t.sqrt (Eventually.of_forall fun i => (q₀ i).le)).mul
    (j.sqrt (Eventually.of_forall fun i => (h i).le)).poly).mul
    (Poly.constant b (Real.sqrt (mass E 1))⁻¹)).of_le
  refine Eventually.of_forall fun i => ?_
  have w : r i ^ d * r i = q i := by
    rw [← Real.rpow_natCast,← Real.rpow_add_one (h i).ne']
    unfold r
    rw [← Real.rpow_mul (q₀ _).le,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have e := h i
  have o := a i
  rw [Modulus.volume E e,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (l i).2 (by positivity :
    0 ≤ (Real.sqrt (r i ^ d * mass E 1))⁻¹)).trans ?_
  rw [← w,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
  have g : 0 < r i ^ d := by positivity
  field_simp
  rw [Real.sq_sqrt g.le,Real.sq_sqrt e.le]

end Continuum.SmoothingRadius
