module

public import Continuum.BandError

/-!
# Composing a movable field with a Lipschitz function on its range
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
namespace Continuum.LipFamily

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

variable {A B : ℕ → Full E →L[ℂ] Full E}

def LipschitzOn (φ : ℂ → ℂ) (D : Set ℂ) (M : ℝ) :=
  ∀ x ∈ D, ∀ y ∈ D, ‖φ x - φ y‖ ≤ M * ‖x-y‖

theorem vector {f : Full E} {φ : ℂ → ℂ} {D : Set ℂ} {M : ℝ} (z : 0 ∈ D)
    (d : ∀ᵐ x ∂volume, f x ∈ D) (l : LipschitzOn φ D M) (m : Measurable φ) :
    ∃ g : Full E, (∀ᵐ x ∂volume, g x = φ (f x) - φ 0) ∧
      ‖g‖ ≤ M*‖f‖ ∧ ∀ a, ‖translate a g - g‖ ≤ M*‖translate a f - f‖ := by
  have p : ∀ᵐ x ∂volume, ‖φ (f x)-φ 0‖ ≤ M*‖f x‖ := by
    filter_upwards [d] with x t
    simpa only [sub_zero] using l _ t _ z
  have k : MemLp (fun x => φ (f x) - φ 0) 2 volume :=
    ((Lp.memLp f).norm.const_mul M).mono'
      (((m.comp (Lp.stronglyMeasurable f).measurable).sub measurable_const).aestronglyMeasurable) p
  let g : Full E := k.toLp _
  have h : g =ᵐ[volume] fun x => φ (f x) - φ 0 := k.coeFn_toLp
  refine ⟨g,h,?_,fun a => ?_⟩
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h,p] with x t u
    rwa [t]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have e := (measurePreserving_add_right volume a).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub (translate a g) g,Lp.coeFn_sub (translate a f) f,
    WholeSpace.slide a g,WholeSpace.slide a f,h,e.ae h,d,e.ae d] with x b c s t u v j w
  rw [b,c,Pi.sub_apply,Pi.sub_apply,s,t,v,u,sub_sub_sub_cancel_right]
  exact l _ w _ j

theorem apply {φ : ℕ → ℂ → ℂ} {D : ℕ → Set ℂ}
    (h : Movable b f) (m : ∀ i, Measurable (φ i))
    (z : ∀ i, 0 ∈ D i) (d : ∀ i, ∀ᵐ x ∂volume, f i x ∈ D i)
    (l : ∀ i, LipschitzOn (φ i) (D i) (p i)) (v : Poly b p)
    (a : Poly b (fun i => φ i 0)) (o : ∀ i, Bound volume (fun x => φ i (f i x)) (q i))
    (w : Poly b q) (t : ∀ i, Acts (A i) (fun x => φ i (f i x))) :
    Spatial b A ∧ Spatial b (fun i => adjoint (A i)) := by
  choose g e j u using fun i => vector (z i) (d i) (l i) (m i)
  have G : Movable b g := by
    refine ⟨(v.mul h.size.norm).of_le (Eventually.of_forall j),fun x k => ?_⟩
    exact ((h.shift x k).norm.left v).of_le (Eventually.of_forall fun i => u i (x i))
  refine MultiplierFamily.pair w o t a G (fun i => ?_)
  filter_upwards [e i] with x y
  rw [y,add_sub_cancel]

end Continuum.LipFamily
