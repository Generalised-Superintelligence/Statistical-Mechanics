module

public import Thermal.PeriodicDefects

/-!
# Averaging along a lattice direction

A translate commutes with every other translation. Averaging in one
direction therefore preserves invariance already obtained in other
directions. The new invariance follows by telescoping the two endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Thermal.Specification Thermal.SquareSignal
open Thermal.Patterns Thermal.Pure

namespace Thermal.TranslationAverage

def slide (a : Plane) (x : State) := move x a

theorem add (a b : Plane) (x : State) : slide a (slide b x) = slide (a+b) x := by
  funext i
  simp [slide,move,add_assoc]

theorem cont (a : Plane) : Continuous (slide a) := continuous_pi fun _ => continuous_apply _

def fixed (a : Plane) (μ : Law Plane) :=
  ∀ f : State → ℝ, Continuous f →
    (∫ x, f (slide a x) ∂(μ : Measure State)) = ∫ x, f x ∂(μ : Measure State)

theorem closed (a : Plane) : IsClosed {μ | fixed a μ} := by
  unfold fixed
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun hf =>
    isClosed_eq (continuous_mean (hf.comp (cont a))) (continuous_mean hf)

theorem preserving {a : Plane} {μ : Law Plane} (s : fixed a μ) :
    MeasurePreserving (slide a) (μ : Measure State) (μ : Measure State) := by
  refine ⟨(cont a).measurable,?_⟩
  have e : μ.map (slide a) = μ := by
    apply means_injective
    funext f
    unfold means
    rw [ProbabilityMeasure.toMeasure_map,integral_map (cont a).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    exact s f f.continuous
  rw [← ProbabilityMeasure.toMeasure_map,e]

def average (a : Plane) (μ : Law Plane) (n : ℕ) : Law Plane :=
  ⟨(↑(n+1:ℕ):ENNReal)⁻¹ • ∑ k ∈ range (n+1), (μ.map (slide (k • a)) : Measure State), by
    constructor
    simp only [smul_apply,sum_apply,measure_univ,
      smul_eq_mul,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

variable {a b : Plane} {μ : Law Plane} {f : State → ℝ}

theorem formula (a : Plane) (μ : Law Plane) (n : ℕ) (c : Continuous f) :
    (∫ x, f x ∂(average a μ n : Measure State)) =
      (1 / ((n:ℝ)+1)) * ∑ k ∈ range (n+1), ∫ x, f (slide (k • a) x) ∂(μ : Measure State) := by
  change (∫ x, f x ∂((↑(n+1:ℕ):ENNReal)⁻¹ •
    ∑ k ∈ range (n+1), (μ.map (slide (k • a)) : Measure State))) = _
  rw [integral_smul_measure,integral_finsetSum_measure]
  · simp only [ENNReal.toReal_inv,Nat.cast_add,Nat.cast_one,
      smul_eq_mul,one_div]
    congr 1
    exact sum_congr rfl fun k _ => by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map (cont _).measurable.aemeasurable c.aestronglyMeasurable
  · exact fun _ _ => c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem persists (fixes : fixed b μ) (a : Plane) (n : ℕ) : fixed b (average a μ n) := by
  intro f hf
  rw [formula (f := fun x => f (slide b x)) _ _ _ (hf.comp (cont b)),formula _ _ _ hf]
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [add,add_comm b]
  simpa only [Function.comp_apply,add] using fixes (f ∘ slide (k • a)) (hf.comp (cont _))

theorem asymptotic (a : Plane) (μ : Law Plane) (f : Test Plane) :
    Tendsto (fun n => (∫ x, f (slide a x) ∂(average a μ n : Measure State)) -
      ∫ x, f x ∂(average a μ n : Measure State)) atTop (𝓝 0) := by
  let g (k : ℕ) := ∫ x, f (slide (k • a) x) ∂(μ : Measure State)
  have bound (k : ℕ) : ‖g k‖ ≤ ‖f‖ := by
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := (μ : Measure State))
        (f := fun x => f (slide (k • a) x)) (C := ‖f‖)
        (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖f‖+‖f‖)
  rw [zero_mul] at t
  apply squeeze_zero_norm _ t
  intro n
  have e (k : ℕ) : (∫ x, f (slide a (slide (k • a) x)) ∂(μ : Measure State)) = g (k+1) := by
    simp only [g,succ_nsmul,add,add_comm a]
  rw [formula (f := fun x => f (slide a x)) _ _ _ (f.continuous.comp (cont a)),formula _ _ _ f.continuous,← mul_sub,
    ← sum_sub_distrib]
  simp_rw [e]
  change ‖_ * (∑ k ∈ range (n+1), (g (k+1)-g k))‖ ≤ _
  rw [sum_range_sub,norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/(n+1))]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (bound _) (bound _)))
    (by positivity)

end Thermal.TranslationAverage
