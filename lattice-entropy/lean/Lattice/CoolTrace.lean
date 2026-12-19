module

public import Lattice.SampleWarm

/-!
# Continuity of the variance and entropy traces on a finite sample
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff Lattice.Symbol
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid)
open Lattice.CropDrift (avgError mean abs_integrable constants)
open Lattice.Cooling (occupation valid)
open Lattice.Atoms (region)
open Lattice.LevelChart (lift Coordinates)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Lattice.SampleEstimate
open Lattice.EntropySampling (Observable)
open Lattice.CropRemainder (q m)
open Lattice.SlabResponse (Regular)
open Lattice.SampleRemainder (residual Sections)
open Continuum.Directions (Sphere)
open Continuum.Dilation (loss)
open Continuum.FirstVariation (variation)
open scoped ENNReal
open Lattice.SampleDirection (difference prediction variance)
open Lattice.Symbol (Occupation coeff hermitian)
open Lattice.FlowRelative (distance coeff_bound distance_nonneg)
namespace Lattice.CoolTrace

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
    {L T a b c C B η δ β t₀ : ℝ} {Q R : Finset (Grid d) → ℝ} {P : Prop}
variable {g e : UnitAddTorus d → ℝ} {μ α : ℝ}
    {U : Finset (Patch (region D))} {f : ℝ → ℝ}
    {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {s t : UnitAddTorus d → ℝ}

theorem entry (h : Occupation s) (j : Grid d) : ‖coeff s j‖ ≤ 1 :=
  WarmMoment.norm_coeff_le (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.bounds x).1]
    exact (h.bounds x).2) j

theorem square_entry (hs : Occupation s) (ht : Occupation t) (j : Grid d) :
    |Complex.normSq (coeff s j) - Complex.normSq (coeff t j)| ≤ 2*distance s t := by
  rw [← Complex.sq_norm,← Complex.sq_norm,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith [entry hs j,entry ht j])
    ((abs_norm_sub_norm_le ..).trans (coeff_bound hs ht j)) (abs_nonneg _) (by norm_num)

theorem row (hs : Occupation s) (ht : Occupation t) (A : Finset (Grid d)) (i : Grid d) :
    |(∫ x, s x^2) - ∑ j ∈ A, Complex.normSq (coeff s (j-i)) -
      ((∫ x, t x^2) - ∑ j ∈ A, Complex.normSq (coeff t (j-i)))| ≤
      (1+(A.card:ℝ))*2*distance s t := by
  have h₁ : |(∫ x, s x^2)-(∫ x, t x^2)| ≤ 2*distance s t := by
    rw [← integral_sub hs.square ht.square,distance,← integral_const_mul]
    refine (abs_integral_le_integral_abs ..).trans ?_
    apply integral_mono (hs.square.sub ht.square).abs ((hs.integral.sub ht.integral).abs.const_mul _)
    intro x
    have a := hs.bounds x
    have b := ht.bounds x
    change |s x^2-t x^2| ≤ _
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg a.1 b.1)]
    exact mul_le_mul_of_nonneg_right (by linarith [a.2,b.2]) (abs_nonneg _)
  have h₂ : |(∑ j ∈ A, Complex.normSq (coeff s (j-i))) -
      ∑ j ∈ A, Complex.normSq (coeff t (j-i))| ≤ (A.card:ℝ)*(2*distance s t) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
      (fun j _ => square_entry hs ht (j-i))).trans_eq (by simp))
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem rows (hs : Occupation s) (A : Finset (Grid d)) :
    Surface.excess s A = ∑ i ∈ A, ((∫ x, s x^2)-∑ j ∈ A, Complex.normSq (coeff s (j-i))) := by
  have e : (coeff s 0).re = (∫ x, s x^2)+Symbol.bulk s := by
    rw [Symbol.diagonal,Symbol.bulk,← integral_add hs.square (show Integrable
      (fun x => s x*(1-s x)) by
      convert hs.integral.sub hs.square using 1
      funext x
      rw [Pi.sub_apply]
      ring)]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp;ring)
  rw [Surface.excess,Sampling.varianceTrace,Crystal.varianceTrace_eq _ _ (hermitian s),e]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

theorem variance_bound (hs : Occupation s) (ht : Occupation t) (A : Finset (Grid d)) :
    |Surface.excess s A-Surface.excess t A| ≤ 2*(1+(A.card:ℝ))^2*distance s t := by
  rw [rows hs,rows ht,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun i _ => row hs ht A i)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have u : (A.card:ℝ) ≤ 1+A.card := by linarith
  refine (mul_le_mul_of_nonneg_right u (by positivity [distance_nonneg s t])).trans_eq ?_
  ring

#print axioms variance_bound

theorem unit (hs : Occupation s) (ht : Occupation t) : distance s t ≤ 1 := by
  exact (integral_mono (hs.integral.sub ht.integral).abs (integrable_const (1:ℝ))
    (FlowRelative.abs_diff_le_one hs ht)).trans_eq (by simp)

theorem joint (hα : 0 < α) :
    ∃ p ∈ Ioo (0:ℝ) 1, ∃ C > 0, ∀ {s t : UnitAddTorus d → ℝ}
      (hs : Occupation s) (ht : Occupation t) (A : Finset (Grid d)),
      |SampleRemainder.residual s α (SiteTrace.excess hs (entropy α)) A -
        SampleRemainder.residual t α (SiteTrace.excess ht (entropy α)) A| ≤
      C*(1+(A.card:ℝ))^2*(distance s t)^p := by
  obtain ⟨p,hp,K,hK,u⟩ := FlowRelative.excess_bound hα
  refine ⟨p,hp,K+2*|weight α|,by positivity,?_⟩
  intro s t hs ht A
  have q : distance s t ≤ (distance s t)^p := by
    rcases (distance_nonneg s t).eq_or_lt with z|p
    · rw [← z];positivity
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge p (unit hs ht) hp.2.le
  have v := (variance_bound hs ht A).trans (mul_le_mul_of_nonneg_left q (by positivity))
  unfold SampleRemainder.residual
  rw [sub_sub_sub_comm,← mul_sub]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (u hs ht A) (mul_le_mul_of_nonneg_left v (abs_nonneg _))).trans_eq (by ring)

/-- Both zero-temperature traces have the same variance-subtracted value. -/
theorem zero {mg : Measurable g} {hα : 0 < α} (h : Observable (valid mg 0 0) hα Q) :
    Q = SiteTrace.excess (valid mg 0 0) (entropy α) := by
  rcases h with rfl|rfl
  · rfl
  · have j : ∀ {u : UnitAddTorus d → ℝ} (hu : Occupation u),
        u = Symbol.filled (Cooling.seaSet g 0) →
        OuterTrace.entropyM hu hα = SiteTrace.excess hu (entropy α) := by
      intro u hu he
      subst u
      exact (OuterPurity.entropyM_eq (Cooling.sea_meas mg 0) hα).trans
        (SamplingCooling.sea_excess_eq_trace (Cooling.sea_meas mg 0)
          (TraceLimit.entropy_zeroBoundary hα)).symm
    exact j _ (by simp [occupation])

#print axioms joint
#print axioms zero

end Lattice.CoolTrace
