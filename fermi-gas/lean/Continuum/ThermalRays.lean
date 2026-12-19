module

public import Continuum.ReferenceMoment

/-!
# Weighted Cauchy rays

A surface point supplies a unit direction and a multiplier between
zero and one. Its decay ensures a finite first moment for a fixed
temperature. Neither the mass nor the cosine bound uses that decay.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions
open Continuum.WarmComparison Continuum.ReferenceMoment
namespace Continuum.ThermalRays

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]

structure Data (X E : Type*) [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E] where
  direction : X → E
  normal : Measurable direction
  norm : ∀ u, ‖direction u‖ = 1
  weight : X × ℝ → ℝ
  meas : Measurable weight
  range : ∀ p, weight p ∈ Icc (0:ℝ) 1
  decay : ∃ B : ℝ, ∀ p : X × ℝ, weight p * |p.2| ≤ B

variable (σ : Measure X) [IsFiniteMeasure σ] (q : Data X E)

def line (p : X × ℝ) := p.2 • q.direction p.1

def space := (σ.prod CauchyRay.law).withDensity (fun p => ENNReal.ofReal (q.weight p))

def rays := (space σ q).map (line q)

omit [FiniteDimensional ℝ E] in
theorem measurable : Measurable (line q) :=
  measurable_snd.smul (q.normal.comp measurable_fst)

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem weight_int : Integrable q.weight (σ.prod CauchyRay.law) := by
  refine Cosine.bounded q.meas (K := 1) fun p => ?_
  rw [abs_of_nonneg (q.range p).1]
  exact (q.range p).2

instance finite : IsFiniteMeasure (rays σ q) := by
  let _ : IsFiniteMeasure (space σ q) := isFiniteMeasure_withDensity_ofReal (weight_int σ q).2
  exact Measure.isFiniteMeasure_map _ _

omit [FiniteDimensional ℝ E] [IsFiniteMeasure σ] in
theorem image {f : E → ℝ} (m : Measurable f) :
    (∫ x, f x ∂rays σ q) =
      ∫ p, q.weight p * f (line q p) ∂σ.prod CauchyRay.law := by
  rw [rays,integral_map (measurable q).aemeasurable m.aestronglyMeasurable,space,
    integral_withDensity_eq_integral_toReal_smul q.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (q.range _).1,smul_eq_mul]

omit [FiniteDimensional ℝ E] [IsFiniteMeasure σ] in
theorem integrate {f : E → ℝ} (m : Measurable f) :
    Integrable f (rays σ q) ↔
      Integrable (fun p => q.weight p * f (line q p)) (σ.prod CauchyRay.law) := by
  rw [rays,integrable_map_measure m.aestronglyMeasurable (measurable q).aemeasurable,space]
  let w := fun p => (q.weight p).toNNReal
  have h : Measurable w := q.meas.real_toNNReal
  change Integrable (f ∘ line q) ((σ.prod CauchyRay.law).withDensity (fun p => ↑(w p))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀ h.aemeasurable]
  simp only [w,Function.comp_apply,NNReal.smul_def,Real.coe_toNNReal _ (q.range _).1,smul_eq_mul]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem line_norm (p : X × ℝ) : ‖line q p‖ = |p.2| := by
  rw [line,norm_smul,q.norm,mul_one,Real.norm_eq_abs]

omit [FiniteDimensional ℝ E] in
theorem first : Integrable (fun x : E => ‖x‖) (rays σ q) := by
  rw [integrate σ q continuous_norm.measurable]
  obtain ⟨B,b⟩ := q.decay
  refine Cosine.bounded (q.meas.mul (measurable q).norm) (K := B) fun p => ?_
  rw [abs_of_nonneg (mul_nonneg (q.range p).1 (norm_nonneg _)),line_norm]
  exact b p

omit [FiniteDimensional ℝ E] in
theorem mass : (rays σ q).real univ ≤ σ.real univ := by
  have v := image σ q (f := fun _ => 1) measurable_const
  simp only [integral_const,smul_eq_mul,mul_one] at v
  rw [v]
  have h := integral_mono (weight_int σ q) (integrable_const (1:ℝ)) (fun p => (q.range p).2)
  have r := Measure.prod_prod (μ := σ) (ν := CauchyRay.law)
    (univ : Set X) (univ : Set ℝ)
  simp only [univ_prod_univ,measure_univ,mul_one] at r
  simpa only [integral_const,smul_eq_mul,mul_one,Measure.real,r] using h

omit [FiniteDimensional ℝ E] in
theorem linear (y : E) : deficit (rays σ q) y ≤ σ.real univ * ‖y‖ := by
  have b : Integrable (fun p => cost (line q p) y) (σ.prod CauchyRay.law) :=
    Cosine.bounded (by have := measurable q; unfold cost; fun_prop) (fun _ => amount ..)
  have j := (integrate σ q (by unfold cost; fun_prop)).mp (Cosine.finite (rays σ q) y)
  rw [deficit,image σ q (by unfold cost; fun_prop)]
  refine (integral_mono j b (fun p => mul_le_of_le_one_left
    (sub_nonneg.mpr (cos_le_one _)) (q.range p).2)).trans ?_
  rw [integral_prod _ b,← smul_eq_mul,← integral_const]
  refine integral_mono b.integral_prod_left (integrable_const _) ?_
  intro u
  have i : Integrable (fun t => cos (t*⟪q.direction u,y⟫)) CauchyRay.law :=
    Cosine.bounded (by fun_prop) (fun _ => abs_cos_le_one _)
  simp only [line,cost,real_inner_smul_left,integral_sub (integrable_const _) i,CauchyRay.cosine,
    integral_const,probReal_univ,one_smul]
  have a := abs_real_inner_le_norm (q.direction u) y
  rw [q.norm,one_mul] at a
  linarith only [a,Real.add_one_le_exp (-|⟪q.direction u,y⟫|)]

omit [FiniteDimensional ℝ E] in
theorem envelope {K : ℝ} (p : σ.real univ ≤ K) :
    Envelope (rays σ q) K :=
  ⟨measureReal_nonneg.trans p,(mass σ q).trans p,fun y =>
    (linear σ q y).trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))⟩

end Continuum.ThermalRays
