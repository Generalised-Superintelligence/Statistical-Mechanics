module

public import Continuum.OffBandProjectionKernel
public import Continuum.OffBandProjectionLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Explicit exterior of the half-line Fourier compression
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap FourierTransform
open scoped ComplexConjugate InnerProductSpace Classical FourierTransform Real
open Continuum.Band (Window Dom kernel)
open Continuum.RoundWindow (reference)
open Continuum.IntervalShells (segment)
open Continuum.IntervalHalf (half)
namespace Continuum.OffBandProjection

local notation "Γ" => (reference ℝ)
abbrev bandMeasure : Measure ℝ := volume.restrict (reference ℝ).region

def pole (f : Dom Γ) (x p : ℝ) : ℂ := f p / ((x-p:ℝ):ℂ)

def exterior (f : Dom Γ) (x : ℝ) : ℂ :=
  (Complex.I / (2 * (Real.pi:ℂ))) * ∫ p in (reference ℝ).region, f p / ((x-p:ℝ):ℂ)

theorem band_abs {p : ℝ} (h : p ∈ (reference ℝ).region) : |p| < 1 := by
  change p ∈ Metric.ball 0 1 at h
  simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using h

theorem pole_separation {x p : ℝ} (hx : 1 < |x|) (hp : p ∈ (reference ℝ).region) :
    0 < |x|-1 ∧ |x|-1 ≤ |x-p| := by
  have h := abs_add_le (x-p) p
  rw [sub_add_cancel] at h
  exact ⟨by linarith,by linarith [band_abs hp]⟩

theorem pole_integrable (f : Dom Γ) {x : ℝ} (hx : 1 < |x|) :
    Integrable (pole f x) bandMeasure := by
  let _ : IsFiniteMeasure bandMeasure := isFiniteMeasure_restrict.mpr (Band.finite Γ).ne
  have base : Integrable (fun p => f p) bandMeasure := (Lp.memLp f).integrable (by norm_num)
  have m : Measurable (fun p : ℝ => ((x-p:ℝ):ℂ)⁻¹) := by fun_prop
  have bound : ∀ᵐ p ∂bandMeasure, ‖((x-p:ℝ):ℂ)⁻¹‖ ≤ (|x|-1)⁻¹ := by
    filter_upwards [ae_restrict_mem (reference ℝ).measurable] with p hp
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs]
    exact inv_anti₀ (pole_separation hx hp).1 (pole_separation hx hp).2
  apply (base.bdd_mul m.aestronglyMeasurable bound).congr
  exact ae_of_all _ fun t => by
    simp [pole,div_eq_mul_inv,mul_comm]

def oscillating (s p : ℝ) :=
  Complex.exp ((↑(s*p):ℂ) * Complex.I)

theorem oscillating_norm (s p : ℝ) : ‖oscillating s p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem oscillating_integrable {v : ℝ → ℂ} (h : Integrable v bandMeasure) (s x : ℝ) :
    Integrable (fun p => oscillating s (x-p) * v p) bandMeasure := by
  have hm : Measurable (fun p : ℝ => oscillating s (x-p)) := by unfold oscillating; fun_prop
  refine h.bdd_mul hm.aestronglyMeasurable (c := 1) ?_
  exact ae_of_all _ fun _ => (oscillating_norm _ _).le

theorem phase_split (s x p : ℝ) :
    oscillating s (x-p) = oscillating s x * oscillating s (-p) := by
  rw [oscillating,oscillating,oscillating,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem decay (v : ℝ → ℂ) :
    Tendsto (fun s : ℝ => ∫ p in (reference ℝ).region, oscillating s (-p) * v p) atTop (𝓝 0) := by
  let u := (reference ℝ).region.indicator v
  have step : Tendsto (fun s : ℝ => (2*Real.pi)⁻¹ * s) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by positivity)).mpr tendsto_id
  have h := ((Real.zero_at_infty_fourier u).mono_left atTop_le_cocompact).comp step
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change 𝓕 u ((2*Real.pi)⁻¹*s) =
    ∫ p in (reference ℝ).region, oscillating s (-p) * v p
  rw [Real.fourier_eq',← integral_indicator (reference ℝ).measurable]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  by_cases hp : p ∈ (reference ℝ).region
  · simp only [u,indicator_of_mem hp,oscillating,smul_eq_mul,Real.inner_apply]
    congr 2
    push_cast
    field_simp
  · simp [u,hp]

theorem outside_oscillation (v : ℝ → ℂ) (x : ℝ) :
    Tendsto (fun s : ℝ => oscillating s x *
      ∫ p in (reference ℝ).region, oscillating s (-p) * v p) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (decay v).norm
  rw [norm_zero] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change ‖∫ p in (reference ℝ).region, oscillating s (-p) * v p‖ =
    ‖oscillating s x * ∫ p in (reference ℝ).region, oscillating s (-p) * v p‖
  rw [norm_mul,oscillating_norm,one_mul]

theorem finite_exterior_expansion (f : Dom Γ) {s x : ℝ} (hs : 0 ≤ s) (hx : 1 < |x|) :
    backward (truncated Γ s f) x =
      exterior f x - (Complex.I / (2 * (Real.pi:ℂ))) *
        (oscillating s x * ∫ p in (reference ℝ).region, oscillating s (-p) * pole f x p) := by
  let c : ℂ := Complex.I / (2 * (Real.pi:ℂ))
  let v := pole f x
  have iv : Integrable v bandMeasure := pole_integrable f hx
  have ph :
      (∫ p in (reference ℝ).region, oscillating s (x-p) * v p) =
        oscillating s x * ∫ p in (reference ℝ).region, oscillating s (-p) * v p := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change oscillating s (x-p) * v p = oscillating s x * (oscillating s (-p) * v p)
      rw [phase_split,mul_assoc]
  calc
    _ = ∫ p in (reference ℝ).region, finiteKernel s x p * f p := lifted_kernel Γ s f x
    _ = c * ∫ p in (reference ℝ).region, v p - oscillating s (x-p) * v p := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (reference ℝ).measurable] with p hp
      have diff : x ≠ p := by
        intro h
        rw [h] at hx
        linarith [band_abs hp]
      rw [eval_kernel hs diff]
      simp only [factor,c,v,pole,oscillating,div_eq_mul_inv]
      ring
    _ = _ := by
      rw [integral_sub iv (oscillating_integrable iv s x),ph]
      simp only [exterior,pole,v,c,mul_sub]

theorem pointwise_limit (f : Dom Γ) {x : ℝ} (hx : 1 < |x|) :
    Tendsto (fun s : ℝ => backward (truncated Γ s f) x) atTop (𝓝 (exterior f x)) := by
  have h := (tendsto_const_nhds (x := exterior f x)).sub ((outside_oscillation (pole f x) x).const_mul
    (Complex.I / (2 * (Real.pi:ℂ))))
  rw [mul_zero,sub_zero] at h
  exact h.congr' ((eventually_ge_atTop (0:ℝ)).mono fun s hs =>
    (finite_exterior_expansion f hs hx).symm)

theorem exterior_points :
    ∀ᵐ x : ℝ ∂volume.restrict (reference ℝ).regionᶜ, 1 < |x| := by
  filter_upwards [ae_restrict_mem (reference ℝ).measurable.compl,
    ae_restrict_of_ae (volume.ae_ne (1:ℝ)),ae_restrict_of_ae (volume.ae_ne (-1:ℝ))] with x h e₁ e₂
  have hle : 1 ≤ |x| := by
    by_contra! a
    apply h
    change x ∈ Metric.ball 0 1
    simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using a
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hle ⊢
    exact lt_of_le_of_ne hle e₁.symm
  · rw [abs_of_nonpos h] at hle ⊢
    apply lt_of_le_of_ne hle
    intro e
    apply e₂
    linarith

theorem exterior_ae (f : Dom Γ) :
    fullHalf Γ f =ᵐ[volume.restrict (reference ℝ).regionᶜ] exterior f := by
  obtain ⟨s,hs,hlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (lifted_limit Γ f)).exists_seq_tendsto_ae'
  have hrep : ∀ᵐ x : ℝ ∂volume, ∀ n : ℕ,
      lifted Γ (s n) f x = backward (truncated Γ (s n) f) x :=
    ae_all_iff.mpr fun n => lifted_ae Γ (s n) f
  filter_upwards [ae_restrict_of_ae hlim,ae_restrict_of_ae hrep,exterior_points] with x a b hx
  exact tendsto_nhds_unique (a.congr' (Eventually.of_forall b)) ((pointwise_limit f hx).comp hs)

theorem exterior_mem (f : Dom Γ) :
    MemLp (exterior f) 2 (volume.restrict (reference ℝ).regionᶜ) :=
  (ZeroExtension.restrict_mem (reference ℝ).regionᶜ (fullHalf Γ f)).ae_eq (exterior_ae f)

theorem form (f g : Dom Γ) :
    ⟪f,(half - half*half) g⟫_ℂ =
      ∫ x in (reference ℝ).regionᶜ, star (exterior f x) * exterior g x := by
  change ⟪f,(IntervalHalf.halfFor Γ - IntervalHalf.halfFor Γ * IntervalHalf.halfFor Γ) g⟫_ℂ = _
  rw [full_defect,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ZeroExtension.action (reference ℝ).regionᶜ (fullHalf Γ f),
    ZeroExtension.action (reference ℝ).regionᶜ (fullHalf Γ g),
    exterior_ae f,exterior_ae g] with x a b c d
  rw [a,b,c,d,RCLike.inner_apply,mul_comm]
  rfl

#print axioms exterior_mem
#print axioms form

end Continuum.OffBandProjection
