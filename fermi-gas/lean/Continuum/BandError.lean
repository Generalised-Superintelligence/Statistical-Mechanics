module

public import Continuum.RegularPacket

/-!
# Replacing a Fourier multiplier away from a set of small measure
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
namespace Continuum.BandError

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

variable {A B : ℕ → Full E →L[ℂ] Full E}

variable {S : ℕ → Set E}

def Close (b : Scale) (U V : ℕ → Set E) : Prop :=
  ∃ (r : ℕ → ℝ) (S : ℕ → Set E), (∀ i, 0 < r i) ∧ Rapid b (fun i => (r i)⁻¹) ∧
    (∀ i, MeasurableSet (S i)) ∧ (∀ i, volume (S i) < ∞) ∧
    Rapid b (fun i => volume.real (S i)) ∧
    ∀ᶠ i in atTop, ∀ ξ : E, ‖ξ‖ ≤ r i → ξ ∉ S i → (ξ ∈ U i ↔ ξ ∈ V i)

theorem thin (h : Regular b f) (m : ∀ i, MeasurableSet (S i))
    (d : ∀ i, volume (S i) < ∞) (e : Rapid b (fun i => volume.real (S i))) :
    Rapid b (fun i => band (S i) (f i)) := by
  obtain ⟨p,j,l⟩ := h.frequency
  apply ((e.sqrt (Eventually.of_forall fun _ => measureReal_nonneg)).mul j.norm).of_le
  refine Eventually.of_forall fun i => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [FrequencyCut.energy (m _),mul_pow,Real.sq_sqrt measureReal_nonneg]
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun ξ =>
    sq_nonneg ‖(𝓕 (f i) : Full E) ξ‖) (integrableOn_const (d _).ne (C := ‖p i‖^2)) ?_) ?_
  · filter_upwards [ae_restrict_of_ae (l i)] with ξ a
    exact pow_le_pow_left₀ (norm_nonneg _) (a.trans (le_abs_self _)) _
  rw [setIntegral_const,smul_eq_mul]

theorem bound {U V S : Set E} {r : ℝ} (u : MeasurableSet U) (v : MeasurableSet V)
    (s : MeasurableSet S) (e : ∀ ξ : E, ‖ξ‖ ≤ r → ξ ∉ S → (ξ ∈ U ↔ ξ ∈ V)) (f : Full E) :
    ‖band U f-band V f‖ ≤ ‖band S f‖ + ‖band (closedBall (0:E) r)ᶜ f‖ := by
  let T := (closedBall (0:E) r)ᶜ
  have w : MeasurableSet T := measurableSet_closedBall.compl
  have a : ‖band U f-band V f‖^2 ≤ ‖band S f‖^2+‖band T f‖^2 := by
    rw [← Lp.norm_fourier_eq (band U f-band V f),fourier_sub,← HilbertRows.square,
      ← Lp.norm_fourier_eq (band S f),← Lp.norm_fourier_eq (band T f),
      ← HilbertRows.square,← HilbertRows.square]
    have i (g : Full E) := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp
      (Lp.memLp g)
    rw [← integral_add (i _) (i _)]
    apply integral_mono_ae (i _) ((i _).add (i _))
    filter_upwards [Lp.coeFn_sub (𝓕 (band U f)) (𝓕 (band V f)),
      FrequencyCut.values u f,FrequencyCut.values v f,FrequencyCut.values s f,
      FrequencyCut.values w f] with ξ b j k l p
    simp only [b,Pi.sub_apply,Pi.add_apply,j,k,l,p]
    by_cases h : ξ ∈ S ∨ ξ ∈ T
    · have g : ‖(𝓕 f : Full E) ξ‖^2 ≤
          ‖S.indicator (⇑(𝓕 f : Full E)) ξ‖^2 + ‖T.indicator (⇑(𝓕 f : Full E)) ξ‖^2 := by
        rcases h with h|h
        · rw [indicator_of_mem h]; exact le_add_of_nonneg_right (sq_nonneg _)
        rw [indicator_of_mem h]; exact le_add_of_nonneg_left (sq_nonneg _)
      refine le_trans ?_ g
      by_cases d : ξ ∈ U <;> by_cases q : ξ ∈ V <;> simp [d,q]
    push Not at h
    have q := e ξ (by simpa [T] using h.2) h.1
    by_cases d : ξ ∈ U <;> simp [d,← q] <;> positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (a.trans ?_)
  rw [add_sq]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem rapid (h : Regular b f) (u : ∀ i, MeasurableSet (U i))
    (v : ∀ i, MeasurableSet (V i)) (d : Close b U V) :
    Rapid b (fun i => band (U i) (f i) - band (V i) (f i)) := by
  obtain ⟨r,S,p,t,m,w,q,c⟩ := d
  exact (thin h m w q).sum (h.toMovable.tail p t) (c.mono fun i a =>
    bound (u i) (v i) (m i) a _)

end Continuum.BandError
