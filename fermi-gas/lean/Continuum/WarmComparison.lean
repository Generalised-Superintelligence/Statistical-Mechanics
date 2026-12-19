module

public import Continuum.TangentMeasure

/-!
# Comparing two spectra before taking the area limit

Only a quadratic bound on their difference is needed. In particular
there is no uniform first moment hypothesis and no bound on the
derivatives of a temperature-dependent error.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions
open Continuum.HeatTransfer Continuum.BlurError
namespace Continuum.WarmComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν ρ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {K M L R : ℝ} {τ : Measure (Sphere E)} [IsFiniteMeasure τ]

structure Envelope (μ : Measure E) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  mass : μ.real univ ≤ K
  bound : ∀ y, deficit μ y ≤ K*‖y‖

def difference (μ ρ : Measure E) (K : ℝ) :=
  ∀ y, |deficit μ y - deficit ρ y| ≤ K * ‖y‖^2

def charge (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K M : ℝ) :=
  costA E (2*M) * linearCost E K + costB E (2*M) * K

def constant (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K M : ℝ) :=
  2*charge E K M + 4*K*linearCost E M

omit [IsFiniteMeasure μ] in
theorem budget_le (p : Envelope μ K) (m : 0 ≤ M) :
    budget μ (2*M) (linearCost E K) ≤ charge E K M := by
  have w : 0 ≤ ∫ z, ‖z‖^2 ∂stdGaussian E := integral_nonneg (fun _ => sq_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left p.mass (by unfold costB; positivity))

theorem control (p : Envelope μ K) : controlled μ (linearCost E K) :=
  fun _ d => upper p.bound d

theorem remaining (h : difference μ ρ K) (p : 0 ≤ K)
    (k : controlled ν M) {t : ℝ} (d : 0 ≤ t) :
    |smooth μ ν (t^2) (t^3) - smooth ρ ν (t^2) (t^3)| ≤ 2*K*M*t^4 := by
  rw [smooth,smooth,HeatTransfer.dual,HeatTransfer.dual,
    ← integral_sub (weighted_int ν μ _ _) (weighted_int ν ρ _ _),← Real.norm_eq_abs]
  have i := ((weighted_int ν μ (t^2) (t^3)).sub (weighted_int ν ρ (t^2) (t^3))).norm
  refine (norm_integral_le_integral_norm _).trans (le_trans
    (integral_mono i ((tail_int ν (t^2)).const_mul (2*K*t^2)) (fun x => ?_)) ?_)
  · simp only [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (Cosine.positive _ _)]
    refine (mul_le_mul_of_nonneg_left (h _) (Cosine.positive _ _).le).trans ?_
    rw [norm_smul_of_nonneg (pow_nonneg d 3)]
    linarith only [mul_le_mul_of_nonneg_left (paid (t^2) x) (mul_nonneg p (sq_nonneg t))]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (k (t^2) (sq_nonneg t))
    (by positivity : 0 ≤ 2*K*t^2)).trans (le_of_eq (by ring))

theorem estimate (a : Envelope μ K) (b : Envelope ρ K) (h : difference μ ρ K)
    (n : Profile ν M) {r t : ℝ} (p : 1 ≤ r) (d : 0 ≤ t) :
    |pair μ ν (t^3)-pair ρ ν (t^3) -
      (pair μ (dilate ν r) (t^3)-pair ρ (dilate ν r) (t^3))| ≤ constant E K M*t^4 := by
  have f := abs_le.mp (DampedPair.replace (match_pair n p) (control a) d)
  have g := abs_le.mp (DampedPair.replace (match_pair n p) (control b) d)
  have j := abs_le.mp (remaining h a.nonneg (ScaleSpectrum.control n) d)
  have k := abs_le.mp (remaining h a.nonneg (scaled_control n (zero_lt_one.trans_le p)) d)
  have w := mul_le_mul_of_nonneg_right (budget_le a n.nonneg) (pow_nonneg d 4)
  have z := mul_le_mul_of_nonneg_right (budget_le b n.nonneg) (pow_nonneg d 4)
  rw [abs_le,constant]
  constructor <;> linarith only [f.1,f.2,g.1,g.2,j.1,j.2,k.1,k.2,w,z]

theorem compare (a : Envelope μ K) (b : Envelope ρ K) (h : difference μ ρ K)
    (n : Profile ν M) {r : ℝ} (p : 1 ≤ r) (l : 0 < L) :
    |value μ ν L-value ρ ν L - (value μ ν (L*r)-value ρ ν (L*r))| ≤
      constant E K M / L^(1/3:ℝ) := by
  let t := L^(1/3:ℝ)
  have u : 0 < t := by unfold t; positivity
  have eq : t^3 = L := by
    unfold t
    rw [← rpow_mul_natCast l.le,show (1/3:ℝ)*(↑(3:ℕ)) = 1 by norm_num,rpow_one]
  have j := estimate a b h n p (inv_pos.mpr u).le
  rw [inv_pow,eq,ScaleSpectrum.right (zero_le_one.trans p),
    ScaleSpectrum.right (zero_le_one.trans p),← mul_sub] at j
  simp only [value,mul_inv, mul_assoc L,← mul_sub,abs_mul,abs_of_pos l]
  refine (mul_le_mul_of_nonneg_left j l.le).trans (le_of_eq ?_)
  change L * (constant E K M*t⁻¹^4) = constant E K M / t
  rw [← eq]
  field_simp

end Continuum.WarmComparison
