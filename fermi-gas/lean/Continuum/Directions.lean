module

public import Continuum.NumberVariance
public import Continuum.ExponentialChord
public import Continuum.SoftCutoff

/-!
# Direction measures and their Cauchy comparison spectra

The direction measure carries the weight of half the boundary.
Its cosine transform in the sense of convex geometry is a homogeneous
function of degree one. We keep this transform distinct from the
trigonometric deficit used on the Fourier side.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
namespace Continuum.Directions

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0:E) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K M L : ℝ}
variable {σ τ : Measure (Sphere E)} [IsFiniteMeasure σ] [IsFiniteMeasure τ]

def width (σ : Measure (Sphere E)) (x : E) := ∫ u, |⟪(u:E),x⟫| ∂σ

def cauchy (σ : Measure (Sphere E)) :=
  (σ.prod CauchyRay.law).map (fun p => p.2 • (p.1:E))

instance cauchy_finite : IsFiniteMeasure (cauchy σ) := Measure.isFiniteMeasure_map _ _

structure Models (μ : Measure E) (σ : Measure (Sphere E)) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  shift : ∀ x y, |deficit μ (x+y)-deficit μ x| ≤ K*‖y‖
  residue : ∀ x, |deficit μ x - width σ x| ≤ K*‖x‖^2

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unit (u : Sphere E) : ‖(u:E)‖ = 1 := by simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem projection (u : Sphere E) (x : E) : |⟪(u:E),x⟫| ≤ ‖x‖ := by
  simpa only [unit,one_mul] using abs_real_inner_le_norm (u:E) x

omit [FiniteDimensional ℝ E] in
theorem finite_width (σ : Measure (Sphere E)) [IsFiniteMeasure σ] (x : E) :
    Integrable (fun u : Sphere E => |⟪(u:E),x⟫|) σ :=
  Continuum.Cosine.bounded (by fun_prop) (fun u => (abs_abs _).le.trans (projection u x))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem scale (σ : Measure (Sphere E)) (x : E) {t : ℝ} (p : 0 ≤ t) :
    width σ (t • x) = t*width σ x := by
  simp only [width,real_inner_smul_right,abs_mul,abs_of_nonneg p,integral_const_mul]

omit [FiniteDimensional ℝ E] in
theorem width_continuous (σ : Measure (Sphere E)) [IsFiniteMeasure σ] :
    Continuous (width σ) := by
  apply LipschitzWith.continuous (K := (σ.real univ).toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ measureReal_nonneg,width,width,
    ← integral_sub (finite_width σ x) (finite_width σ y),← Real.norm_eq_abs,mul_comm (σ.real univ)]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_abs_sub_abs_le_abs_sub ..).trans ?_
  rw [← inner_sub_right]
  exact projection u _

theorem image (σ : Measure (Sphere E)) [IsFiniteMeasure σ] {f : E → ℝ} {B : ℝ}
    (c : Continuous f) (b : ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂cauchy σ = ∫ u, (∫ t, f (t • (u:E)) ∂CauchyRay.law) ∂σ := by
  rw [cauchy,integral_map (by fun_prop) c.aestronglyMeasurable,
    integral_prod _ (Continuum.Cosine.bounded (by fun_prop) (fun _ => b _))]

theorem transform (σ : Measure (Sphere E)) [IsFiniteMeasure σ] (x : E) :
    deficit (cauchy σ) x = ∫ u, 1-exp (-|⟪(u:E),x⟫|) ∂σ := by
  rw [deficit,image σ (by unfold cost; fun_prop) (fun _ => amount ..)]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  have i : Integrable (fun t => cos (t*⟪(u:E),x⟫)) CauchyRay.law :=
    Continuum.Cosine.bounded (by fun_prop) (fun _ => abs_cos_le_one _)
  simp only [cost,real_inner_smul_left,integral_sub (integrable_const _) i,CauchyRay.cosine,
    integral_const,probReal_univ,one_smul]

omit [FiniteDimensional ℝ E] in
theorem finite_rise (σ : Measure (Sphere E)) [IsFiniteMeasure σ] (x : E) :
    Integrable (fun u : Sphere E => 1-exp (-|⟪(u:E),x⟫|)) σ := by
  refine Continuum.Cosine.bounded (by fun_prop) (K := 1) (fun u => ?_)
  have t := ExponentialChord.bounds (abs_nonneg ⟪(u:E),x⟫)
  rw [abs_of_nonneg t.1]
  exact t.2.1

theorem model (σ : Measure (Sphere E)) [IsFiniteMeasure σ] :
    Models (cauchy σ) σ (σ.real univ) := by
  refine ⟨measureReal_nonneg,fun x y => ?_,fun x => ?_⟩
  · rw [transform,transform,← integral_sub (finite_rise σ _) (finite_rise σ _),
      ← Real.norm_eq_abs,mul_comm (σ.real univ)]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs]
    refine (ExponentialChord.lipschitz (abs_nonneg _) (abs_nonneg _)).trans
      ((abs_abs_sub_abs_le_abs_sub ..).trans ?_)
    rw [inner_add_right,add_sub_cancel_left]
    exact projection u _
  rw [transform,width,← integral_sub (finite_rise σ _) (finite_width σ _),← Real.norm_eq_abs,mul_comm (σ.real univ)]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs]
  exact (ExponentialChord.bounds (abs_nonneg _)).2.2.2.trans
    (pow_le_pow_left₀ (abs_nonneg _) (projection u _) 2)

end Continuum.Directions
