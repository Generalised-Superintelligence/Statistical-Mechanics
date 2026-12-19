module

public import Continuum.ShiftedMultiplier

/-!
# Stability of translation estimates under bounded spatial multipliers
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
namespace Continuum.MultiplierFamily

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

variable {A B : ℕ → Full E →L[ℂ] Full E}

structure Spatial (b : Scale) (A : ℕ → Full E →L[ℂ] Full E) : Prop where
  size : Poly b A
  representation : ∃ (c : ℕ → ℂ) (g : ℕ → Full E), Poly b c ∧ Movable b g ∧
    ∀ i, Acts (A i) (fun x => c i + g i x)

theorem apply (h : Poly b A) (k : Poly b f) : Poly b (fun i => A i (f i)) :=
  h.product k (Eventually.of_forall fun i => (A i).le_opNorm _)

theorem rapid (h : Poly b A) (k : Rapid b f) : Rapid b (fun i => A i (f i)) :=
  k.product h (Eventually.of_forall fun i => ((A i).le_opNorm _).trans (mul_comm _ _).le)

theorem Spatial.movable (h : Spatial b A) (k : Movable b f) :
    Movable b (fun i => A i (f i)) := by
  obtain ⟨c,g,_,w,a⟩ := h.representation
  refine ⟨apply h.size k.size,?_⟩
  intro x u
  obtain ⟨r,j,l,m⟩ := SmoothingRadius.choose E (w.shift x u).norm (fun _ => norm_nonneg _)
  have d := (k.error j l).norm
  have n := h.size.norm
  have o := ((k.shift x u).norm.add d).left n
  refine ((o.add (m.mul k.size.norm)).add (d.left n)).of_le (Eventually.of_forall ?_)
  intro i
  refine (ShiftedMultiplier.cost (x i) (a i) _ (MeanValues.bound (j i) (f i)) (f i)).trans ?_
  exact le_of_eq (by ring)

theorem pair {t : ℕ → E → ℂ} (k : Poly b p) (h : ∀ i, Bound volume (t i) (p i))
    (d : ∀ i, Acts (A i) (t i)) (l : Poly b c) (w : Movable b g)
    (a : ∀ i, t i =ᵐ[volume] fun x => c i + g i x) :
    Spatial b A ∧ Spatial b (fun i => adjoint (A i)) := by
  have e (i : ℕ) : A i = op volume (t i) :=
    Multipliers.unique (d i) (BoundedMultiplier.acts (h i))
  have n : Poly b A := k.of_le (Eventually.of_forall fun i => by
    rw [e i]; exact BoundedMultiplier.estimate (h i))
  refine ⟨⟨n,_,_,l,w,fun i => Multipliers.congr (d i) (a i)⟩,
    n.le (Eventually.of_forall fun _ => (adjoint.norm_map _).le),
    fun i => conj (c i),_,l.le (Eventually.of_forall fun _ => (RCLike.norm_conj _).le),
    w.conjugate,fun i => ?_⟩
  rw [e i]
  refine Multipliers.congr (BoundedMultiplier.star (h i)) ?_
  filter_upwards [Lp.coeFn_star (g i),a i] with x u v
  rw [v,map_add,u]
  rfl

end Continuum.MultiplierFamily
