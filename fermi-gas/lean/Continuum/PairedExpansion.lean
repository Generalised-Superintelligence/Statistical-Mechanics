module

public import Continuum.AngleTerm

/-!
# The two geometric coefficients from a pair of spectra

A matched comparison on each side removes the linear cusp. Only
the product of the two residuals needs a power estimate. Each of the
other three terms contains at least one family of Cauchy lines.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions Continuum.RayDeficit
open Continuum.CauchyPair Continuum.AngleTerm
namespace Continuum.PairedExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K M L : ℝ}
variable {σ τ : Measure (Sphere E)} [IsFiniteMeasure σ] [IsFiniteMeasure τ]

def area (μ ν : Measure E) (σ τ : Measure (Sphere E)) :=
  term σ ν τ + term τ μ σ - penalty σ τ

def prediction (μ ν : Measure E) (σ τ : Measure (Sphere E)) (L : ℝ) :=
  factor * (slope σ τ * log L + area μ ν σ τ)

omit [FiniteDimensional ℝ E] [IsFiniteMeasure σ] [IsFiniteMeasure μ]
  [IsFiniteMeasure ν] [BorelSpace E] in
theorem matching (a : Models μ σ K) (b : Models ν σ M) : matchesAt μ ν (K+M) := by
  refine ⟨add_nonneg a.nonneg b.nonneg,fun x y => ?_,fun x => ?_⟩
  · rw [show deficit μ (x+y) - deficit ν (x+y) - (deficit μ x - deficit ν x) =
      deficit μ (x+y) - deficit μ x - (deficit ν (x+y) - deficit ν x) by ring,add_mul]
    exact (abs_sub ..).trans (add_le_add (a.shift x y) (b.shift x y))
  rw [add_mul]
  have w := abs_sub_le (deficit μ x) (width σ x) (deficit ν x)
  rw [abs_sub_comm (width σ x)] at w
  exact w.trans (add_le_add (a.residue x) (b.residue x))

omit [IsFiniteMeasure σ] in
theorem linear (a : Models μ σ K) : controlled μ (linearCost E K) := by
  intro δ d
  apply Continuum.HeatTransfer.upper _ d
  intro x
  have h := a.shift 0 x
  rw [zero_add,Continuum.Cosine.zero,sub_zero] at h
  exact (le_abs_self _).trans h

theorem dual (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (L : ℝ) :
    value μ ν L = value ν μ L := by rw [value,value,Continuum.NumberVariance.dual]

theorem residual (a : Models μ σ K) (b : Models ν τ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      |value μ ν L - value (cauchy τ) μ L -
        (value (cauchy σ) ν L - value (cauchy σ) (cauchy τ) L)| ≤ C / L^(1/3:ℝ) := by
  let A := linearCost E K
  let B := linearCost E M
  let H := linearCost E (σ.real univ)
  let J := linearCost E (τ.real univ)
  let C := budget μ (M+τ.real univ) A + budget (cauchy σ) (M+τ.real univ) H +
    2*(K+σ.real univ)*B + 2*(K+σ.real univ)*J
  refine ⟨|C|,abs_nonneg _,fun L h => ?_⟩
  have p := zero_lt_one.trans_le h
  let t := L^(1/3:ℝ)
  have u : 0 < t := by unfold t; positivity
  have eq : t^3 = L := by
    unfold t
    rw [← rpow_mul_natCast p.le,show (1/3:ℝ)*(↑(3:ℕ)) = 1 by norm_num,rpow_one]
  have j := mixed_bound (matching a (model σ)) (matching b (model τ))
    (linear a) (linear (model σ)) (linear b) (linear (model τ)) (inv_pos.mpr u).le
  rw [inv_pow,eq] at j
  rw [dual (cauchy τ) μ]
  simp only [value,← mul_sub,abs_mul,abs_of_pos p]
  refine (mul_le_mul_of_nonneg_left j p.le).trans ?_
  change L*(C*t⁻¹^4) ≤ |C|/t
  rw [← eq,show t^3*(C*t⁻¹^4) = C/t by field_simp]
  exact div_le_div_of_nonneg_right (le_abs_self _) u.le

theorem combine {x y z w A B D E' F G H r L : ℝ} (p : 0 < r) (q : r ≤ L)
    (a : |x-y-(z-w)| ≤ E'/r) (b : |y-A| ≤ F/L)
    (c : |z-B| ≤ G/L) (d : |w-D| ≤ H/L) :
    |x-(B+A-D)| ≤ (E'+|F|+|G|+|H|)/r := by
  have bound (u v : ℝ) (h : |u| ≤ v/L) : |u| ≤ |v|/r :=
    h.trans (div_le_div₀ (abs_nonneg _) (le_abs_self _) p q)
  have i := abs_le.mp (bound _ _ b)
  have j := abs_le.mp (bound _ _ c)
  have k := abs_le.mp (bound _ _ d)
  simp only [add_div]
  rw [abs_le] at a ⊢
  constructor <;> linarith only [a.1,a.2,i.1,i.2,j.1,j.2,k.1,k.2]

theorem expansion (a : Models μ σ K) (b : Models ν τ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      |value μ ν L - prediction μ ν σ τ L| ≤ C / L^(1/3:ℝ) := by
  obtain ⟨C,p,h⟩ := residual a b
  refine ⟨C + |price K * τ.real univ| + |price M * σ.real univ| +
    |price (τ.real univ) * σ.real univ|,by positivity,fun L u => ?_⟩
  have v := zero_lt_one.trans_le u
  have j := Continuum.CauchyPair.expansion a τ u
  rw [symmetry τ σ] at j
  have l := Continuum.CauchyPair.expansion (model τ) σ u
  rw [correction] at l
  have w := combine (by positivity : 0 < L^(1/3:ℝ))
    ((Real.rpow_le_rpow_of_exponent_le u (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (rpow_one L)) (h L u) j (Continuum.CauchyPair.expansion b σ u) l
  refine (le_of_eq ?_).trans w
  unfold prediction area
  congr 1
  ring

end Continuum.PairedExpansion
