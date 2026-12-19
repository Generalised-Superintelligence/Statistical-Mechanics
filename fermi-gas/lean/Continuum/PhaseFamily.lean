module

public import Continuum.LipFamily

/-!
# Uniform control of the analytic factors and the boundary phase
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
open Continuum.MultiplierFamily (Spatial)
open Continuum.RegularPacket (Regular)
open Continuum.HardySplit (lower)
open Continuum.HardyLog (Data part first)
open Continuum.LipFamily (LipschitzOn)
open Continuum.FlatPhase (spin rotation)
open Continuum.FlatResponse (response)
namespace Continuum.PhaseFamily

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

variable {A B : ℕ → Full E →L[ℂ] Full E}

variable {ν : ℕ → E} {s : ℕ → ℝ}

theorem exponential {x y : ℂ} {m : ℝ} (u : x.re ≤ m) (v : y.re ≤ m) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp m * ‖x-y‖ := by
  have c : Convex ℝ {z : ℂ | z.re ≤ m} := convex_halfSpace_le Complex.reLm.isLinear m
  exact c.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z h => by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr h) v u

def angle (z : ℂ) := Complex.exp (-((z.im : ℂ)) * Complex.I)

theorem angle_lip : LipschitzOn angle univ 1 := by
  intro x _ y _
  have w (z : ℂ) : (-((z.im : ℂ)) * Complex.I).re ≤ 0 := by simp
  refine (exponential (w x) (w y)).trans ?_
  rw [Real.exp_zero,← sub_mul,norm_mul,Complex.norm_I,mul_one,neg_sub_neg,
    ← Complex.ofReal_sub,← Complex.sub_im,Complex.norm_real,Real.norm_eq_abs,one_mul,one_mul]
  exact (Complex.abs_im_le_norm _).trans (norm_sub_rev _ _).le

theorem projection (h : Movable b f) (ν : ℕ → E) :
    Movable b (fun i => part (ν i) (f i)) :=
  h.projection fun i => HardySplit.measurable (ν i) 0

theorem unitary (h : Movable b f) (ν : ℕ → E) :
    Spatial b (fun i => rotation (ν i) (f i)) ∧
    Spatial b (fun i => adjoint (rotation (ν i) (f i))) := by
  have m : Measurable angle := by unfold angle; fun_prop
  exact LipFamily.apply (φ := fun _ => angle) (D := fun _ => univ)
    (projection h ν) (fun _ => m) (fun _ => mem_univ _) (fun _ => ae_of_all _ fun _ => mem_univ _)
    (fun _ => angle_lip) (Poly.constant _ _) (Poly.constant _ _)
    (fun i => FlatPhase.bounded (ν i) (f i)) (Poly.constant _ _) (fun i => FlatPhase.acts _ _)

theorem weighted (h : Movable b f) (d : ∀ i, ν i ≠ 0) (k : ∀ i, Data (f i) (p i))
    (r : Poly b (fun i => Real.exp (p i/2))) :
    Spatial b (fun i => first (ν i) (f i)) ∧
    Spatial b (fun i => adjoint (first (ν i) (f i))) := by
  let φ (z : ℂ) := Complex.exp (-z)
  let D (i : ℕ) := {z : ℂ | (-z).re ≤ p i/2}
  have u (i : ℕ) : ∀ᵐ x ∂volume, part (ν i) (f i) x ∈ D i := by
    filter_upwards [HardyLog.estimate (d i) (k i)] with x a
    change (-(part (ν i) (f i) x)).re ≤ p i/2
    rw [Complex.neg_re]
    exact (neg_le_abs _).trans a
  have m : Measurable φ := by unfold φ; fun_prop
  have w (i : ℕ) : 0 ∈ D i := by
    have o := (k i).norm.positive
    simp [D]
    positivity
  have l (i : ℕ) : LipschitzOn φ (D i) (Real.exp (p i/2)) := by
    intro x e y v
    simpa only [neg_sub_neg,norm_sub_rev y x] using exponential
      (show (-x).re ≤ _ from e) (show (-y).re ≤ _ from v)
  refine LipFamily.apply (φ := fun _ => φ) (projection h ν) (fun _ => m) w u l r
    (Poly.constant _ _) ?_ r (fun i => FlatResponse.factor (d i) (k i))
  intro i
  refine ⟨(Real.exp_pos _).le,(m.comp (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable,
    ?_⟩
  filter_upwards [u i] with x e
  unfold φ
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr e

theorem regular (h : Movable b f) (d : ∀ i, ν i ≠ 0) (k : ∀ i, Data (f i) (p i))
    (r : Poly b (fun i => Real.exp (p i/2))) (s : ℕ → ℝ) (w : Regular b g) :
    Regular b (fun i => response (ν i) (s i) (f i) (g i)) := by
  obtain ⟨a,c⟩ := weighted h d k r
  exact ((w.spatial c).projection (fun i => HardySplit.measurable (ν i) (s i))).spatial a

end Continuum.PhaseFamily
