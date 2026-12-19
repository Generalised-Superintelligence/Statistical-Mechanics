module

public import Continuum.ThermalPair

/-!
# Uniform logarithmic growth without a first moment

Doubling the sample cancels the spatial linear term. A Gaussian
cutoff pays for both the quadratic error at low frequencies and
the bounded contribution above the cutoff. Thus every doubling
costs at most a fixed amount, even at zero temperature.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions
open Continuum.WarmComparison
open Continuum.HeatTransfer
namespace Continuum.LogControl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν ρ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {K M L R : ℝ} {τ : Measure (Sphere E)} [IsFiniteMeasure τ]

def increase (ν : Measure E) (L : ℝ) (x : E) :=
  2*deficit ν ((L*2)⁻¹ • x) - deficit ν (L⁻¹ • x)

def rate (ν : Measure E) (M : ℝ) := 2*M + 6*ν.real univ

variable (n : Profile ν M)
include n

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem pointwise (L : ℝ) (x : E) :
    |increase ν L x| ≤ rate ν M * (1 - heat L⁻¹ x) := by
  have h := n.cancel 2 (by norm_num) (L⁻¹ • x)
  rw [smul_smul,mul_comm (2:ℝ)⁻¹,← mul_inv,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
  have b : |increase ν L x| ≤ 6*ν.real univ := by
    rw [increase]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [cap ν ((L*2)⁻¹ • x),cap ν (L⁻¹ • x)]
  have v : heat L⁻¹ x * |increase ν L x| ≤ 2*M*(1-heat L⁻¹ x) := by
    refine (mul_le_mul_of_nonneg_left h (Cosine.positive _ _).le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (paid L⁻¹ x) n.nonneg]
  unfold rate
  linarith only [v,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (Cosine.le_one L⁻¹ x))]

theorem doubling (a : Envelope μ K) (l : 0 < L) :
    |value μ ν (L*2) - value μ ν L| ≤ rate ν M * linearCost E K := by
  have t := (Cosine.integral μ ν (L*2)⁻¹).const_mul (2:ℝ)
  have q := Cosine.integral μ ν L⁻¹
  have h : value μ ν (L*2) - value μ ν L = L * ∫ x, increase ν L x ∂μ := by
    unfold value pair increase
    rw [integral_sub t q,integral_const_mul]
    ring
  have z : 0 ≤ rate ν M := by have := n.nonneg; unfold rate; positivity
  rw [h,abs_mul,abs_of_pos l,← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_mono (t.sub q).norm ((tail_int μ L⁻¹).const_mul (rate ν M))
      (show ∀ x, ‖increase ν L x‖ ≤ _ from fun x => ?_))) l.le).trans ?_
  · rw [Real.norm_eq_abs]; exact pointwise n L x
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (WarmComparison.control a _ (inv_pos.mpr l).le) z) l.le).trans_eq (by field_simp)

def base (ν : Measure E) (K : ℝ) := 4*ν.real univ*K

theorem iterate (a : Envelope μ K) (i : ℕ) {x : ℝ} (p : 1 ≤ x) (q : x ≤ 2) :
    |value μ ν (x*2^i)| ≤ base ν K + i*(rate ν M * linearCost E K) := by
  have u := zero_lt_one.trans_le p
  induction i with
  | zero =>
    rw [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero,value,abs_mul,abs_of_pos u,pair,
      ← Real.norm_eq_abs]
    have b := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun z => deficit ν (x⁻¹ • z)) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact cap ν _)
    refine (mul_le_mul_of_nonneg_left b u.le).trans ?_
    rw [← mul_assoc,base]
    have v := mul_le_mul_of_nonneg_right q (show 0 ≤ ν.real univ from measureReal_nonneg)
    exact mul_le_mul (by linarith only [v]) a.mass measureReal_nonneg (by positivity)
  | succ i ih =>
    rw [pow_succ,← mul_assoc,Nat.cast_succ]
    have t := doubling n a (by positivity : 0 < x*2^i)
    have b := abs_sub_abs_le_abs_sub (value μ ν (x*2^i*2)) (value μ ν (x*2^i))
    linarith only [t,b,ih]

theorem growth (a : Envelope μ K) (l : 1 ≤ L) :
    |value μ ν L| ≤ base ν K + log L / log 2 * |rate ν M * linearCost E K| := by
  obtain ⟨i,p,q⟩ := exists_nat_pow_near l (by norm_num : (1:ℝ) < 2)
  have b : 0 < (2:ℝ)^i := by positivity
  rw [pow_succ,mul_comm] at q
  have t := iterate n a i ((one_le_div b).mpr p) ((div_le_iff₀ b).mpr q.le)
  rw [div_mul_cancel₀ _ b.ne'] at t
  have w := Real.log_le_log b p
  rw [Real.log_pow] at w
  refine t.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg i)).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.log_pos (by norm_num))).mpr w)
      (abs_nonneg _))

end Continuum.LogControl
