module

public import Continuum.MultiplierFamily

/-!
# Fourier bounds for packets after spatial multiplication and frequency restriction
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
namespace Continuum.RegularPacket

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b : Scale} {f g : ℕ → Full E} {a : ℕ → E}
variable {U V : ℕ → Set E} {p q : ℕ → ℝ} {c : ℕ → ℂ}

variable {A B : ℕ → Full E →L[ℂ] Full E}

structure Regular (b : Scale) (f : ℕ → Full E) : Prop extends Movable b f where
  frequency : ∃ p : ℕ → ℝ, Poly b p ∧ ∀ i, ∀ᵐ ξ ∂volume, ‖(𝓕 (f i) : Full E) ξ‖ ≤ p i

theorem Regular.add (h : Regular b f) (k : Regular b g) :
    Regular b (fun i => f i + g i) := by
  obtain ⟨p,l,r⟩ := h.frequency
  obtain ⟨q,m,s⟩ := k.frequency
  refine ⟨h.toMovable.add k.toMovable,_,l.add m,fun i => ?_⟩
  rw [FourierTransform.fourier_add]
  filter_upwards [r i,s i,Lp.coeFn_add (𝓕 (f i)) (𝓕 (g i))] with ξ a d e
  rw [e,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add a d)

theorem Regular.sub (h : Regular b f) (k : Regular b g) :
    Regular b (fun i => f i - g i) := by
  obtain ⟨p,l,r⟩ := h.frequency
  obtain ⟨q,m,s⟩ := k.frequency
  refine ⟨h.toMovable.sub k.toMovable,_,l.add m,fun i => ?_⟩
  rw [fourier_sub]
  filter_upwards [r i,s i,Lp.coeFn_sub (𝓕 (f i)) (𝓕 (g i))] with ξ a d e
  rw [e,Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add a d)

theorem Regular.smul (h : Regular b f) (k : Poly b c) :
    Regular b (fun i => c i • f i) := by
  obtain ⟨p,l,r⟩ := h.frequency
  refine ⟨h.toMovable.smul k,_,k.norm.mul l,fun i => ?_⟩
  rw [fourier_smul]
  filter_upwards [r i,Lp.coeFn_smul (c i) (𝓕 (f i))] with ξ a e
  rw [e,Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left a (norm_nonneg _)

theorem Regular.projection (h : Regular b f) (m : ∀ i, MeasurableSet (U i)) :
    Regular b (fun i => band (U i) (f i)) := by
  obtain ⟨p,l,r⟩ := h.frequency
  refine ⟨h.toMovable.projection m,_,l,fun i => ?_⟩
  filter_upwards [FrequencyCut.values (m i) (f i),r i] with ξ d e
  by_cases j : ξ ∈ U i
  · rwa [d,indicator_of_mem j]
  rw [d,indicator_of_notMem j,norm_zero]
  exact (norm_nonneg _).trans e

theorem bound {A : Full E →L[ℂ] Full E} {f g : Full E} {c : ℂ} {m : ℝ}
    (a : Acts A (fun x => c + g x))
    (h : ∀ᵐ ξ ∂volume, ‖(𝓕 f : Full E) ξ‖ ≤ m) :
    ∀ᵐ ξ ∂volume, ‖(𝓕 (A f) : Full E) ξ‖ ≤ ‖c‖ * m + ‖g‖ * ‖f‖ := by
  have u : A f - c • f =ᵐ[volume] fun x => g x * f x := by
    filter_upwards [a f,Lp.coeFn_sub (A f) (c • f),Lp.coeFn_smul c f] with x l n t
    rw [n,Pi.sub_apply,l,t,Pi.smul_apply,smul_eq_mul,add_mul,add_sub_cancel_left]
  have l := FourierMotion.representative u (BandProduct.integrable g f)
  rw [fourier_sub,fourier_smul] at l
  filter_upwards [h,l,Lp.coeFn_sub (𝓕 (A f)) (c • 𝓕 f),Lp.coeFn_smul c (𝓕 f)] with ξ d e j k
  rw [j,Pi.sub_apply,k,Pi.smul_apply,sub_eq_iff_eq_add] at e
  rw [e,add_comm]
  exact (norm_add_le _ _).trans (add_le_add (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left d (norm_nonneg _))
    (BandProduct.value _ _ _))

theorem Regular.spatial (h : Regular b f) (k : Spatial b A) :
    Regular b (fun i => A i (f i)) := by
  obtain ⟨p,l,r⟩ := h.frequency
  obtain ⟨c,g,m,w,a⟩ := k.representation
  exact ⟨k.movable h.toMovable,_,(m.norm.mul l).add (w.size.norm.mul h.size.norm),
    fun i => bound (a i) (r i)⟩

end Continuum.RegularPacket
