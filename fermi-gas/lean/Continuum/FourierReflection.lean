module

public import Continuum.FourierMotion

/-!
# Complex conjugation and reflection on Fourier space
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
namespace Continuum.FourierReflection

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem conjugate (f : E → ℂ) (ξ : E) :
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕 f (-ξ)) := by
  rw [Real.fourier_eq',Real.fourier_eq',← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [inner_neg_right,smul_eq_mul,smul_eq_mul,map_mul,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,mul_neg,← neg_mul,← Complex.ofReal_neg,
    mul_neg,neg_neg]

theorem continuous : Continuous (star : Full E → Full E) := by
  apply Isometry.continuous
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← HilbertRows.square,← HilbertRows.square]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (star x) (star y),Lp.coeFn_star x,Lp.coeFn_star y,
    Lp.coeFn_sub x y] with t h a b d
  rw [h,d,Pi.sub_apply,Pi.sub_apply,a,b]
  change ‖conj (x t) - conj (y t)‖ ^ 2 = _
  rw [← map_sub,RCLike.norm_conj]

theorem reflection (f : Full E) : 𝓕 (star f) = star (reflect (𝓕 f)) := by
  let _ : ContinuousStar (Full E) := ⟨continuous⟩
  refine FourierMotion.density (P := fun g => 𝓕 (star g) = star (reflect (𝓕 g))) f ?_ ?_
  · exact isClosed_eq ((fourierCLM ℂ (Full E)).continuous.comp continuous_star)
      ((reflect ∘L fourierCLM ℂ (Full E)).continuous.star)
  intro g
  let u : Full E := g.toLp 2
  have e : star u =ᵐ[volume] fun x => conj (g x) := by
    filter_upwards [Lp.coeFn_star u,g.coeFn_toLp 2] with x h k
    exact h.trans (congrArg conj (show u x = g x from k))
  have b : Integrable (fun x => conj (g x)) := by
    refine (g.integrable (μ := volume)).norm.mono' (Complex.continuous_conj.comp g.continuous).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => le_of_eq (RCLike.norm_conj _)
  have v : ⇑(𝓕 u : Full E) =ᵐ[volume] 𝓕 (⇑g) :=
    FourierMotion.representative (g.coeFn_toLp 2) g.integrable
  apply Lp.ext
  refine (FourierMotion.representative e b).trans ?_
  filter_upwards [Lp.coeFn_star (reflect (𝓕 u)),WholeSpace.flip (𝓕 u),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae v] with p a h k
  exact (conjugate g p).trans ((congrArg conj (h.trans k).symm).trans a.symm)

theorem values (f : Full E) : ⇑(𝓕 (star f) : Full E) =ᵐ[volume]
    fun x => conj ((𝓕 f : Full E) (-x)) := by
  rw [reflection]
  filter_upwards [Lp.coeFn_star (reflect (𝓕 f)),WholeSpace.flip (𝓕 f)] with p h k
  exact h.trans (congrArg conj k)

theorem shift_values (f : Full E) (a : E) :
    ⇑(𝓕 (modulate a f) : Full E) =ᵐ[volume] fun x => (𝓕 f : Full E) (x-a) := by
  rw [FourierMotion.modulation]
  simpa only [sub_eq_add_neg] using WholeSpace.slide (-a) (𝓕 f)

end Continuum.FourierReflection
