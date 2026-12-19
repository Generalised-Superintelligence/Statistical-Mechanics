module

public import Continuum.HardyLog
public import Continuum.FactorIdentity

/-!
# Exact response to a bounded logarithmic weight at a flat Fermi surface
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
open Continuum.HardySplit (lower)
open Continuum.ExponentialLimit (field)
open Continuum.HardyLog (Data part first second)
open Continuum.DressedProjection (Solves)
namespace Continuum.FlatResponse

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

variable {ν : E} {s : ℝ}

variable {T V₀ : Full E →L[ℂ] Full E}

theorem factor (h : ν ≠ 0) (k : Data f M) :
    Acts (first ν f) (fun x => Complex.exp (-part ν f x)) := by
  refine Multipliers.congr (BoundedMultiplier.acts (ExponentialLimit.bound
    (HardyLog.low h k))) ?_
  filter_upwards [Lp.coeFn_neg (part ν f)] with x a
  rw [field,a,Pi.neg_apply]

theorem reflected (h : ν ≠ 0) (k : Data f M) :
    Acts (second ν f) (fun x => Complex.exp (conj (part ν f x))) := by
  refine Multipliers.congr (BoundedMultiplier.acts (ExponentialLimit.bound
    (HardyLog.high h k))) ?_
  filter_upwards [Lp.coeFn_star (part ν f)] with x a
  rw [field,a]
  rfl

theorem dual (h : ν ≠ 0) (k : Data f M) :
    Acts (adjoint (first ν f)) (fun x => Complex.exp (-conj (part ν f x))) := by
  refine Multipliers.congr (BoundedMultiplier.star (ExponentialLimit.bound
    (HardyLog.low h k))) ?_
  filter_upwards [Lp.coeFn_neg (part ν f)] with x a
  rw [field,a,Pi.neg_apply,← Complex.exp_conj,map_neg]

theorem normal (h : ν ≠ 0) (k : Data f M) : second ν f * adjoint (first ν f) = 1 := by
  refine Multipliers.unique (Multipliers.congr
    (Multipliers.product (reflected h k) (dual h k)) ?_) Multipliers.one
  refine ae_of_all _ fun x => ?_
  rw [Pi.mul_apply,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,Pi.one_apply]

theorem weighted (h : ν ≠ 0) (k : Data f M) (a : Acts T (field f)) :
    T * first ν f = second ν f := by
  refine Multipliers.unique (Multipliers.congr (Multipliers.product a (factor h k)) ?_)
    (reflected h k)
  filter_upwards [HardyLog.split h k] with x e
  rw [Pi.mul_apply,field,← Complex.exp_add,← e]
  congr 1
  abel

def response (ν : E) (s : ℝ) (f : Full E) :=
  first ν f * band (lower ν s) * adjoint (first ν f)

theorem theorem_one (h : ν ≠ 0) (k : Data f M)
    (a : Acts (1+V₀) (field f)) (e : adjoint V₀ = V₀) (s : ℝ) :
    Solves (band (lower ν s)) (response ν s f) V₀ :=
  FactorIdentity.solves (FrequencyCut.symmetric (HardySplit.measurable _ _)) e
    (HardyLog.left h k s) (HardyLog.right h k s) (weighted h k a) (normal h k)

theorem bound (h : ν ≠ 0) (k : Data f M) (s : ℝ) (g : Full E) :
    ‖response ν s f g‖ ≤ Real.exp M * ‖g‖ := by
  have b : ‖first ν f‖ ≤ Real.exp (M/2) :=
    BoundedMultiplier.estimate (ExponentialLimit.bound (HardyLog.low h k))
  rw [response,mul_apply_eq_comp,mul_apply_eq_comp]
  refine ((first ν f).le_of_opNorm_le b _).trans ?_
  rw [show Real.exp M = Real.exp (M/2)*Real.exp (M/2) by
    rw [← Real.exp_add,add_halves],mul_assoc]
  refine mul_le_mul_of_nonneg_left
    ((FrequencyCut.norm (HardySplit.measurable _ _) _).trans ?_) (Real.exp_pos _).le
  exact (adjoint (first ν f)).le_of_opNorm_le (by rw [adjoint.norm_map]; exact b) _

end Continuum.FlatResponse
