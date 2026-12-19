module

public import Continuum.Directions

/-!
# Pairing one spectrum with a distribution of Cauchy lines

On each line the sharp cutoff can be substituted for the Cauchy
kernel with a uniform error of order 1/L. The logarithm and the
directional finite part are then integrated on the sphere.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions Continuum.RayDeficit
namespace Continuum.CauchyPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K M L : ℝ}
variable {σ τ : Measure (Sphere E)} [IsFiniteMeasure σ] [IsFiniteMeasure τ]

def ray (μ : Measure E) (u : E) (t : ℝ) := deficit μ (t • u)

def intercept (μ : Measure E) (τ : Measure (Sphere E)) (u : E) :=
  finitePart (ray μ u) (width τ u)

def line (μ : Measure E) (L : ℝ) (u : E) :=
  L * ∫ t, deficit μ (L⁻¹ • (t • u)) ∂CauchyRay.law

def slope (σ τ : Measure (Sphere E)) := ∫ u, width τ (u:E) ∂σ

def term (σ : Measure (Sphere E)) (μ : Measure E) (τ : Measure (Sphere E)) :=
  ∫ u, intercept μ τ (u:E) ∂σ

def factor := 2/π

def price (K : ℝ) := factor*(π/2+1)*K

omit [FiniteDimensional ℝ E] in
theorem direction (μ : Measure E) [IsFiniteMeasure μ] (L : ℝ) (u : E) (p : 0 < L) :
    line μ L u = factor * SoftCutoff.average (ray μ u) L := by
  have m : Measurable (ray μ u) :=
    ((Continuum.Cosine.limit μ).comp (continuous_id.smul (continuous_const (y := u)))).measurable
  have z (t : ℝ) : ray μ u (-t) = ray μ u t := by
    simp only [ray,deficit,cost,neg_smul,inner_neg_right,cos_neg]
  rw [line,factor,← SoftCutoff.whole m (fun _ _ => cap μ _) p z]
  simp only [ray,smul_smul,div_eq_inv_mul]

omit [FiniteDimensional ℝ E] [IsFiniteMeasure σ] in
theorem line_error (h : Models μ σ K) (q : 1 ≤ L) (u : Sphere E) :
    |line μ L u - factor*(width σ u * log L + intercept μ σ u)| ≤ price K / L := by
  have m : Measurable (ray μ u) := ((Continuum.Cosine.limit μ).comp
    (continuous_id.smul (continuous_const (y := (u:E))))).measurable
  have w (t : ℝ) (p : 0 < t) : |ray μ u t - t*width σ u| ≤ K*t^2 := by
    have k := h.residue (t • (u:E))
    rwa [scale σ _ p.le,norm_smul_of_nonneg p.le,unit,mul_one] at k
  rw [direction _ _ _ (zero_lt_one.trans_le q),intercept,← mul_sub,abs_mul,
    abs_of_pos (show 0 < factor by unfold factor; positivity),price,mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (SoftCutoff.expansion m (fun _ _ => cap μ _) w q)
    (by unfold factor; positivity)

theorem integrable (σ : Measure (Sphere E)) [IsFiniteMeasure σ] (μ : Measure E) [IsFiniteMeasure μ]
    (L : ℝ) :
    Integrable (fun p : Sphere E × ℝ => deficit μ (L⁻¹ • (p.2 • (p.1:E)))) (σ.prod CauchyRay.law) :=
  Continuum.Cosine.bounded (by have := Continuum.Cosine.limit μ; fun_prop) (fun _ => cap μ _)

theorem identity (σ : Measure (Sphere E)) [IsFiniteMeasure σ] (μ : Measure E) [IsFiniteMeasure μ]
    (L : ℝ) : value (cauchy σ) μ L = ∫ u, line μ L (u:E) ∂σ := by
  rw [value,pair,Directions.image σ (f := fun v => deficit μ (L⁻¹ • v))
    (by have := Continuum.Cosine.limit μ; fun_prop) (fun _ => cap μ _)]
  simp only [line,integral_const_mul]

theorem intercept_measurable (μ : Measure E) [IsFiniteMeasure μ] (τ : Measure (Sphere E))
    [IsFiniteMeasure τ] : Measurable (intercept μ τ) := by
  have j : Measurable (fun p : E × ℝ => ray μ p.1 p.2) :=
    (Continuum.Cosine.limit μ).measurable.comp (measurable_snd.smul measurable_fst)
  have i : Measurable (fun p : E × ℝ =>
      (ray μ p.1 p.2 - if p.2 < 1 then p.2 * width τ p.1 else 0) / p.2 ^ 2) := by
    refine (j.sub ?_).div (measurable_snd.pow_const _)
    exact (measurable_snd.mul ((width_continuous τ).measurable.comp measurable_fst)).piecewise
      (measurableSet_Iio.preimage measurable_snd) measurable_const
  change Measurable (fun u => finitePart (ray μ u) (width τ u))
  simp only [finitePart_eq_strict_cutoff]
  exact i.stronglyMeasurable.integral_prod_right'.measurable

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem bounded_width (σ : Measure (Sphere E)) [IsFiniteMeasure σ] (u : Sphere E) :
    |width σ u| ≤ σ.real univ := by
  rw [width,← Real.norm_eq_abs,← one_mul (σ.real univ)]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,abs_abs]
  exact (projection v u).trans_eq (unit u)

theorem finite_intercept (h : Models μ τ K) (σ : Measure (Sphere E)) [IsFiniteMeasure σ] :
    Integrable (fun u : Sphere E => intercept μ τ (u:E)) σ := by
  have m : Measurable (fun u : Sphere E => intercept μ τ u) :=
    (intercept_measurable μ τ).comp measurable_subtype_coe
  refine Continuum.Cosine.bounded m (K := (price K+2*μ.real univ)/factor) (fun u => ?_)
  have e := line_error h (le_refl 1) u
  rw [log_one,mul_zero,zero_add,div_one,abs_sub_comm] at e
  have d : |line μ 1 u| ≤ 2*μ.real univ := by
    rw [line,one_mul,← Real.norm_eq_abs]
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := CauchyRay.law)
        (f := fun t => deficit μ ((1:ℝ)⁻¹ • (t • (u:E))))
        (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact cap μ _))
  have p : 0 < factor := by unfold factor; positivity
  rw [le_div_iff₀ p,mul_comm,← abs_of_pos p,← abs_mul]
  linarith only [(abs_sub_abs_le_abs_sub ..).trans e,d]

theorem expansion (h : Models μ τ K) (σ : Measure (Sphere E)) [IsFiniteMeasure σ] (p : 1 ≤ L) :
    |value (cauchy σ) μ L - factor * (slope σ τ * log L + term σ μ τ)| ≤
      (price K * σ.real univ)/L := by
  have a : Integrable (fun u : Sphere E => line μ L (u:E)) σ :=
    (integrable σ μ L).integral_prod_left.const_mul L
  have j : Integrable (fun u : Sphere E => width τ u) σ :=
    Continuum.Cosine.bounded (ρ := σ) ((width_continuous τ).measurable.comp measurable_subtype_coe)
      (bounded_width τ)
  have b : Integrable (fun u : Sphere E => width τ u * log L + intercept μ τ u) σ :=
    (j.mul_const (log L)).add (finite_intercept h σ)
  rw [identity,slope,term,← integral_mul_const,← integral_add (j.mul_const _) (finite_intercept h σ),
    ← integral_const_mul,← integral_sub a (b.const_mul factor),← Real.norm_eq_abs,
    mul_comm (price K),mul_div_assoc,mul_comm]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs]; exact line_error h p u)

end Continuum.CauchyPair
