module

public import Continuum.BandSupport

/-!
# Addition of Fourier supports via the two-space inner product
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
namespace Continuum.BandProduct

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {f g : Full E} {a : E} {U V : Set E}

theorem integrable (f g : Full E) : Integrable (fun x => f x*g x) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (star f) g).congr ?_
  filter_upwards [Lp.coeFn_star f] with x h
  rw [RCLike.inner_apply',h]
  change conj (conj (f x))*g x = _
  rw [starRingEnd_apply,starRingEnd_apply,star_star]

theorem integral (f g : Full E) (ξ : E) :
    𝓕 (fun x => f x*g x) ξ = ⟪modulate ξ (star f),g⟫_ℂ := by
  rw [Real.fourier_eq',L2.inner_def]
  apply integral_congr_ae
  filter_upwards [WholeSpace.acts ξ (star f),Lp.coeFn_star f] with x h k
  rw [RCLike.inner_apply',h,k,WholeSpace.character,map_mul]
  change _ = conj (Complex.exp ((↑(2*Real.pi*⟪x,ξ⟫_ℝ):ℂ)*Complex.I)) *
    conj (conj (f x)) * g x
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,
    ← neg_mul,← Complex.ofReal_neg,neg_mul,neg_mul,starRingEnd_apply,
    starRingEnd_apply,star_star,smul_eq_mul,mul_assoc,mul_assoc]

theorem value (f g : Full E) (ξ : E) :
    ‖𝓕 (fun x => f x*g x) ξ‖ ≤ ‖f‖*‖g‖ := by
  rw [integral]
  refine (norm_inner_le_norm _ _).trans ?_
  have e : ‖star f‖ = ‖f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← HilbertRows.square,← HilbertRows.square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star f] with x h
    rw [h]
    change ‖conj (f x)‖^2 = _
    rw [RCLike.norm_conj]
  rw [WholeSpace.norm_modulate,e]

theorem flip (f : Full E) (ξ : E) :
    ⇑(𝓕 (modulate ξ (star f)) : Full E) =ᵐ[volume] fun p => conj ((𝓕 f : Full E) (ξ-p)) := by
  filter_upwards [FourierReflection.shift_values (star f) ξ,
    (measurePreserving_sub_right volume ξ).quasiMeasurePreserving.ae
      (FourierReflection.values f)] with p h k
  change (𝓕 (star f) : Full E) (p-ξ) = conj ((𝓕 f : Full E) (-(p-ξ))) at k
  rw [h,k,neg_sub]

theorem spectrum (h : InBand U f) (k : InBand V g) {W : Set E}
    (p : ∀ x ∈ U, ∀ y ∈ V, x+y ∈ W) {r : Full E} (e : r =ᵐ[volume] fun x => f x*g x) :
    InBand W r := by
  filter_upwards [FourierMotion.representative e (integrable f g)] with ξ w d
  rw [w,integral,← Lp.inner_fourier_eq,L2.inner_def]
  apply integral_eq_zero_of_ae
  have a : MeasurePreserving (fun x => ξ-x) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume ξ).comp (Measure.measurePreserving_neg volume)
  filter_upwards [flip f ξ,a.quasiMeasurePreserving.ae h,k] with x c m n
  change _ = (0 : ℂ)
  by_cases j : x ∈ V
  · have u : ξ-x ∉ U := fun l => d (by simpa using p _ l _ j)
    rw [c,m u,map_zero,inner_zero_left]
  rw [n j,inner_zero_right]

end Continuum.BandProduct
