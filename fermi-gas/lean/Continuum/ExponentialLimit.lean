module

public import Continuum.MeanValues
public import Continuum.ExponentialBand

/-!
# Passing to unbounded one-sided logarithms with bounded real part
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
namespace Continuum.ExponentialLimit

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

theorem strong {h : ℕ → Full E} (hl : ∀ᵐ x ∂volume, Tendsto (fun n => h n x) atTop (𝓝 (f x)))
    {w : E → ℝ} (wi : Integrable (fun x => w x ^ 2))
    (b : ∀ n, ∀ᵐ x ∂volume, ‖h n x - f x‖ ≤ w x) :
    Tendsto h atTop (𝓝 f) := by
  have d := tendsto_integral_of_dominated_convergence
    (F := fun n x => ‖(h n - f) x‖ ^ 2) (f := fun _ => (0 : ℝ)) _ (fun n =>
      (((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).aestronglyMeasurable)) wi
    (by
      intro n
      filter_upwards [b n,Lp.coeFn_sub (h n) f] with x u t
      rw [t,Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) u 2)
    (by
      filter_upwards [hl,ae_all_iff.mpr (fun n => Lp.coeFn_sub (h n) f)] with x u e
      simp only [e,Pi.sub_apply]
      simpa using (u.sub_const (f x)).norm.pow 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [HilbertRows.square,Real.sqrt_sq (norm_nonneg _),integral_zero,
    Real.sqrt_zero] using d.sqrt

def field (f : Full E) (x : E) := Complex.exp (f x)

theorem bound (p : ∀ᵐ x ∂volume, (f x).re ≤ M) :
    Bound volume (field f) (Real.exp M) := by
  refine ⟨(Real.exp_pos _).le,Complex.continuous_exp.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable f),?_⟩
  filter_upwards [p] with x t
  rw [field,Complex.norm_exp]
  exact Real.exp_le_exp.mpr t

theorem converge {h : ℕ → Full E} (p : ∀ n, ∀ᵐ x ∂volume, (h n x).re ≤ M)
    (s : ∀ᵐ x ∂volume, (f x).re ≤ M)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => h n x) atTop (𝓝 (f x))) (g : Full E) :
    Tendsto (fun n => op volume (field (h n)) g) atTop (𝓝 (op volume (field f) g)) := by
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  refine strong (w := fun x => (2*Real.exp M)*‖g x‖) ?_ ?_ ?_
  · filter_upwards [ae_all_iff.mpr (fun n => BoundedMultiplier.acts (bound (p n)) g),
      BoundedMultiplier.acts (bound s) g,hl] with x a b t
    simp only [a,b,field]
    exact (Complex.continuous_exp.continuousAt.tendsto.comp t).mul_const _
  · simpa only [mul_pow (2*Real.exp M)] using i.const_mul ((2*Real.exp M)^2)
  intro n
  filter_upwards [BoundedMultiplier.acts (bound (p n)) g, BoundedMultiplier.acts (bound s) g,
    (bound (p n)).estimate,(bound s).estimate] with x a b u v
  rw [a,b,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
    (by rw [two_mul]; exact add_le_add u v)) (norm_nonneg _)

theorem preserve (p : ∀ᵐ x ∂volume, (f x).re ≤ M) (m : MeasurableSet U)
    (u : InBand U f) (n : MeasurableSet V) (v : InBand V g)
    (b : ∀ x ∈ U, ∀ y ∈ V, x+y ∈ V) :
    InBand V (op volume (field f) g) := by
  have d := (BallMean.limit f).comp (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one
    (r := (1:ℝ)/2) (by norm_num) (by norm_num))
  obtain ⟨s,_,l⟩ := (tendstoInMeasure_of_tendsto_Lp d).exists_seq_tendsto_ae
  let r (n : ℕ) := ((1:ℝ)/2) ^ s n
  have t (n : ℕ) : 0 < r n := by unfold r; positivity
  have w (n : ℕ) := MeanValues.upper (t n) p
  refine (BandSupport.closed n).mem_of_tendsto
    (converge (h := fun j => smooth (r j) f) w p l g) (Eventually.of_forall ?_)
  intro j
  have e := BoundedMultiplier.acts (MeanValues.bound (t j) f)
  have a := Multipliers.unique (BoundedMultiplier.acts (bound (w j))) (ExponentialBand.acts e)
  change InBand V (op volume (field (smooth (r j) f)) g)
  rw [a]
  exact ExponentialBand.stable (BallMean.spectrum m u _) v b n e

end Continuum.ExponentialLimit
