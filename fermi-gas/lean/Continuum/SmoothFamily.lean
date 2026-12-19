module

public import Continuum.Modulus
public import Continuum.PowerChoice

/-!
# Quantitative L² compactness under rescaled translations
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
namespace Continuum.SmoothFamily

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

/-- Uniform power control of translations, expressed without choosing exponents. -/
structure Movable (b : Scale) (f : ℕ → Full E) : Prop where
  size : Poly b f
  shift : ∀ a : ℕ → E, Rapid b a →
    Rapid b (fun i => translate (a i) (f i) - f i)

theorem Movable.add (h : Movable b f) (k : Movable b g) :
    Movable b (fun i => f i + g i) := by
  refine ⟨h.size.add k.size,fun a w => ?_⟩
  apply ((h.shift a w).add (k.shift a w)).congr
  exact Eventually.of_forall fun _ => by dsimp only; rw [map_add]; abel

theorem Movable.sub (h : Movable b f) (k : Movable b g) :
    Movable b (fun i => f i - g i) := by
  refine ⟨h.size.sub k.size,fun a w => ?_⟩
  apply ((h.shift a w).sub (k.shift a w)).congr
  exact Eventually.of_forall fun _ => by dsimp only; rw [map_sub]; abel

theorem Movable.smul (h : Movable b f) (k : Poly b c) :
    Movable b (fun i => c i • f i) := by
  refine ⟨k.smul h.size,fun a w => ?_⟩
  apply ((h.shift a w).smul_right k).congr
  exact Eventually.of_forall fun _ => by dsimp only; rw [map_smul,smul_sub]

theorem Movable.projection (h : Movable b f) (m : ∀ i, MeasurableSet (U i)) :
    Movable b (fun i => band (U i) (f i)) := by
  refine ⟨h.size.le (Eventually.of_forall fun i => FrequencyCut.norm (m i) _),fun a w => ?_⟩
  apply (h.shift a w).le
  refine Eventually.of_forall fun i => ?_
  rw [FrequencyCut.commutes (m i),← map_sub]
  exact FrequencyCut.norm (m i) _

theorem Movable.error (h : Movable b f) (p₀ : ∀ i, 0 < p i) (k : Rapid b p) :
    Rapid b (fun i => f i - smooth (p i) (f i)) := by
  choose a e d using fun i => Modulus.low (f i) (p₀ i)
  apply (h.shift a (k.of_le (Eventually.of_forall e))).le
  exact Eventually.of_forall fun i => (norm_sub_rev _ _).le.trans (d i)

theorem Movable.tail (h : Movable b f) (p₀ : ∀ i, 0 < p i)
    (k : Rapid b (fun i => (p i)⁻¹)) :
    Rapid b (fun i => band (closedBall (0:E) (p i))ᶜ (f i)) := by
  obtain ⟨C,_,d⟩ := Modulus.high E
  choose a e l using fun i => d (f i) (p i) (p₀ i)
  have u : Rapid b a := (k.left (Poly.constant b C)).of_le (Eventually.of_forall e)
  exact (h.shift a u).le (Eventually.of_forall l)

theorem Movable.conjugate (h : Movable b f) :
    Movable b (fun i => star (f i)) := by
  have n (u : Full E) : ‖star u‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← HilbertRows.square,← HilbertRows.square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star u] with x d
    rw [d]
    exact congrArg (· ^ (2:ℕ)) (RCLike.norm_conj (u x))
  refine ⟨h.size.le (Eventually.of_forall fun _ => (n _).le),fun a w => ?_⟩
  apply (h.shift a w).le
  refine Eventually.of_forall fun i => ?_
  have y : translate (a i) (star (f i)) = star (translate (a i) (f i)) := by
    apply Lp.ext
    filter_upwards [WholeSpace.slide (a i) (star (f i)),Lp.coeFn_star (translate (a i) (f i)),
      WholeSpace.slide (a i) (f i),(measurePreserving_add_right volume (a i)).quasiMeasurePreserving.ae
        (Lp.coeFn_star (f i))] with x t u v k
    rw [t,u,k]
    exact congrArg (star : ℂ → ℂ) v.symm
  have e : star (translate (a i) (f i)) - star (f i) = star (translate (a i) (f i) - f i) := by
    generalize translate (a i) (f i) = t
    generalize f i = g
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (star t) (star g),Lp.coeFn_star t,Lp.coeFn_star g,
      Lp.coeFn_star (t-g),Lp.coeFn_sub t g] with x l o k d v
    rw [l,Pi.sub_apply,o,k,d]
    change star (t x) - star (g x) = star ((t-g) x)
    rw [v,Pi.sub_apply,star_sub]
  rw [y,e,n]

end Continuum.SmoothFamily
