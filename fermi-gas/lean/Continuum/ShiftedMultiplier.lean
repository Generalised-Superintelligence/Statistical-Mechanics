module

public import Continuum.SmoothingRadius

/-!
# Commuting a multiplier through translation after averaging the input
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
open Continuum.Rates (Scale Poly Rapid)
open Continuum.SmoothFamily (Movable)
namespace Continuum.ShiftedMultiplier

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

variable {r M : ℝ}

variable {A : Full E →L[ℂ] Full E} {c : ℂ} {m : E → ℂ}

theorem undo (a : E) (f : Full E) : translate a (translate (-a) f) = f := by
  apply Lp.ext
  filter_upwards [WholeSpace.slide a (translate (-a) f),
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae
      (WholeSpace.slide (-a) f)] with x h k
  rw [h,k,add_neg_cancel_right]

theorem pass (a : E) (h : Acts A (fun x => c + g x)) (v : Full E)
    (k : Bound volume v M) :
    translate a (A (translate (-a) v)) - A v = op volume v (translate a g - g) := by
  apply Lp.ext
  have q := (measurePreserving_add_right volume a).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub (translate a (A (translate (-a) v))) (A v),
    WholeSpace.slide a (A (translate (-a) v)),q.ae (h (translate (-a) v)),
    q.ae (WholeSpace.slide (-a) v),h v,BoundedMultiplier.acts k (translate a g - g),
    Lp.coeFn_sub (translate a g) g,WholeSpace.slide a g] with x e i j l u d p t
  rw [e,Pi.sub_apply,i,j,l,add_neg_cancel_right,u,d,p,Pi.sub_apply,t]
  ring

theorem cost (a : E) (h : Acts A (fun x => c + g x)) (v : Full E)
    (k : Bound volume v M) (f : Full E) :
    ‖translate a (A f) - A f‖ ≤
      ‖A‖*(‖translate a f-f‖ + ‖f-v‖) + M*‖translate a g-g‖ + ‖A‖*‖f-v‖ := by
  have e : translate a (A f) - A f =
      translate a (A (f-translate (-a) v)) +
      op volume v (translate a g - g) + A (v-f) := by
    rw [← pass a h v k,map_sub,map_sub,map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_
    ((op volume v).le_of_opNorm_le (BoundedMultiplier.estimate k) _))) ?_)
  · rw [WholeSpace.norm_translate]
    refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg A))
    rw [← WholeSpace.norm_translate a (f-translate (-a) v),map_sub,undo]
    exact norm_sub_le_norm_sub_add_norm_sub _ f _
  · rw [norm_sub_rev f]
    exact A.le_opNorm _

end Continuum.ShiftedMultiplier
