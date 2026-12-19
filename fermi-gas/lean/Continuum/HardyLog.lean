module

public import Continuum.HardySplit

/-!
# Bounds and spectral supports for the logarithmic factors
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
namespace Continuum.HardyLog

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

variable {ν : E} {s : ℝ}

structure Data (f : Full E) (M : ℝ) : Prop where
  real : star f = f
  norm : Bound volume f M

def part (ν : E) (f : Full E) := band (lower ν 0) f

theorem split (h : ν ≠ 0) (k : Data f M) :
    ∀ᵐ x ∂volume, part ν f x + conj (part ν f x) = f x := by
  have e : part ν f + star (part ν f) = f := HardySplit.split h k.real
  filter_upwards [Lp.coeFn_add (part ν f) (star (part ν f)),Lp.coeFn_star (part ν f)]
    with x a b
  rw [e,Pi.add_apply,b] at a
  exact a.symm

theorem estimate (h : ν ≠ 0) (k : Data f M) :
    ∀ᵐ x ∂volume, |(part ν f x).re| ≤ M / 2 := by
  filter_upwards [split h k,k.norm.estimate] with x e w
  have a := (Complex.abs_re_le_norm (f x)).trans w
  rw [← e,Complex.add_re,Complex.conj_re,← two_mul,abs_mul,abs_of_pos
    (show (0:ℝ) < 2 by norm_num)] at a
  linarith

theorem low (h : ν ≠ 0) (k : Data f M) :
    ∀ᵐ x ∂volume, ((-part ν f) x).re ≤ M / 2 := by
  filter_upwards [estimate h k,Lp.coeFn_neg (part ν f)] with x e a
  rw [a,Pi.neg_apply,Complex.neg_re]
  exact (neg_le_abs _).trans e

theorem high (h : ν ≠ 0) (k : Data f M) :
    ∀ᵐ x ∂volume, (star (part ν f) x).re ≤ M / 2 := by
  filter_upwards [estimate h k,Lp.coeFn_star (part ν f)] with x e a
  rw [a]
  exact (le_abs_self _).trans e

theorem negative (ν : E) (f : Full E) :
    InBand (lower ν 0) (-part ν f) := by
  rw [← zero_sub (part ν f)]
  exact BandSupport.sub (BandSupport.zero _) (BandSupport.projection (HardySplit.measurable _ _) _)

theorem positive (h : ν ≠ 0) (f : Full E) :
    InBand (lower ν 0)ᶜ (star (part ν f)) := by
  rw [part,HardySplit.reflected h]
  exact BandSupport.projection (HardySplit.measurable _ _).compl _

def first (ν : E) (f : Full E) := op volume (field (-part ν f))
def second (ν : E) (f : Full E) := op volume (field (star (part ν f)))

theorem left (h : ν ≠ 0) (k : Data f M) (s : ℝ) :
    band (lower ν s)*first ν f*band (lower ν s) = first ν f*band (lower ν s) := by
  have m := HardySplit.measurable ν s
  apply ContinuousLinearMap.ext
  intro x
  exact BandSupport.fixed m (ExponentialLimit.preserve (low h k)
    (HardySplit.measurable ν 0) (negative ν f) m (BandSupport.projection m x)
    (HardySplit.left ν s))

theorem right (h : ν ≠ 0) (k : Data f M) (s : ℝ) :
    band (lower ν s)*second ν f*band (lower ν s) = band (lower ν s)*second ν f := by
  have m := HardySplit.measurable ν s
  apply ContinuousLinearMap.ext
  intro x
  have e : band (lower ν s) (second ν f (band (lower ν s)ᶜ x)) = 0 :=
    BandSupport.disjoint m (ExponentialLimit.preserve (high h k)
      (HardySplit.measurable ν 0).compl (positive h f) m.compl
      (BandSupport.projection m.compl x) (HardySplit.right ν s)) disjoint_compl_right
  rw [FrequencyCut.complement m,map_sub,map_sub,sub_eq_zero] at e
  exact e.symm

end Continuum.HardyLog
