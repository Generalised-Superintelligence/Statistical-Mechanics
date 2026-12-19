module

public import Continuum.BandProduct
public import Continuum.MultiplierSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Invariant spectral subspaces for exponentials of bounded fields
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
namespace Continuum.ExponentialBand

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {A : Full E →L[ℂ] Full E} {M : ℝ}

theorem summation (A : Full E →L[ℂ] Full E) (g : Full E) :
    Tendsto (fun n => (∑ j ∈ Finset.range n, (↑j.factorial : ℂ)⁻¹ • A^j) g)
      atTop (𝓝 (NormedSpace.exp A g)) :=
  ((ContinuousLinearMap.apply ℂ (Full E) g).continuous.tendsto _).comp
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).tendsto_sum_nat

theorem acts (h : Acts A f) : Acts (NormedSpace.exp A) (fun x => Complex.exp (f x)) := by
  intro g
  obtain ⟨s,hs,b⟩ := (tendstoInMeasure_of_tendsto_Lp (summation A g)).exists_seq_tendsto_ae
  have d (n : ℕ) := MultiplierSeries.finite (fun j => Multipliers.scale
    (Multipliers.power h j) (↑j.factorial : ℂ)⁻¹) (Finset.range (s n)) g
  filter_upwards [b,ae_all_iff.2 d] with x l r
  refine tendsto_nhds_unique l ?_
  rw [Complex.exp_eq_exp_ℂ]
  refine Tendsto.congr' (Eventually.of_forall (fun n => ?_))
    ((((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (f x)).tendsto_sum_nat.comp
      hs.tendsto_atTop).mul_const (g x)) : Tendsto _ _ (𝓝 (NormedSpace.exp (f x) * g x)))
  dsimp only [Function.comp_apply]
  simp only [r n,Finset.sum_apply,Pi.smul_apply,Pi.pow_apply]

theorem power (u : InBand U f) (v : InBand V g)
    (b : ∀ x ∈ U, ∀ y ∈ V, x+y ∈ V) (h : Acts A f) (n : ℕ) :
    InBand V ((A^n) g) := by
  induction n with
  | zero => simpa using v
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact BandProduct.spectrum u ih b (h _)

theorem stable (u : InBand U f) (v : InBand V g)
    (b : ∀ x ∈ U, ∀ y ∈ V, x+y ∈ V) (m : MeasurableSet V) (h : Acts A f) :
    InBand V (NormedSpace.exp A g) := by
  refine (BandSupport.closed m).mem_of_tendsto (summation A g) (Eventually.of_forall fun n => ?_)
  change InBand V _
  rw [_root_.sum_apply]
  generalize Finset.range n = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact BandSupport.zero V
  | insert i s t ih =>
    rw [Finset.sum_insert t,_root_.smul_apply]
    exact BandSupport.add (BandSupport.scale (power u v b h i) _) ih

end Continuum.ExponentialBand
