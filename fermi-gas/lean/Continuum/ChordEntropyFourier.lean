module

public import Continuum.ChordEntropyProfile
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The real Fourier transforms of the logistic entropy profiles
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open Continuum.LogisticLaw (density)
open Continuum.RenyiMean (profile)
namespace Continuum.ChordEntropy

def cosine (k u : ℝ) := cos (k*u)
def sine (k u : ℝ) := sin (k*u)

theorem cosine_integrable {f : ℝ → ℝ} (h : Integrable f) (k : ℝ) :
    Integrable (fun u => f u * cosine k u) := by
  have v := h.bdd_mul (f := cosine k) (c := 1)
    (by unfold cosine; fun_prop) (ae_of_all _ fun x => by
      simpa [cosine,Real.norm_eq_abs] using abs_cos_le_one (k*x))
  exact v.congr (ae_of_all _ fun x => mul_comm _ _)

theorem sine_integrable {f : ℝ → ℝ} (h : Integrable f) (k : ℝ) :
    Integrable (fun u => f u * sine k u) := by
  have v := h.bdd_mul (f := sine k) (c := 1)
    (by unfold sine; fun_prop) (ae_of_all _ fun x => by
      simpa [sine,Real.norm_eq_abs] using abs_sin_le_one (k*x))
  exact v.congr (ae_of_all _ fun x => mul_comm _ _)

theorem cosine_limit {f : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto f l (𝓝 0)) (k : ℝ) :
    Tendsto (fun u => f u * cosine k u) l (𝓝 0) := by
  refine squeeze_zero_norm (fun x => ?_) (by simpa using h.norm)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [cosine,Real.norm_eq_abs] using (abs_cos_le_one (k*x)))

theorem sine_limit {f : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto f l (𝓝 0)) (k : ℝ) :
    Tendsto (fun u => f u * sine k u) l (𝓝 0) := by
  refine squeeze_zero_norm (fun x => ?_) (by simpa using h.norm)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [sine,Real.norm_eq_abs] using (abs_sin_le_one (k*x)))

theorem sine_derivative (k u : ℝ) : HasDerivAt (sine k) (k*cosine k u) u := by
  convert (Real.hasDerivAt_sin (k*u)).comp u ((hasDerivAt_id' u).const_mul k) using 1
  · rfl
  · unfold cosine
    ring

theorem cosine_derivative (k u : ℝ) : HasDerivAt (cosine k) (-k*sine k u) u := by
  convert (Real.hasDerivAt_cos (k*u)).comp u ((hasDerivAt_id' u).const_mul k) using 1
  · rfl
  · unfold sine
    ring

theorem by_parts_sine {f g : ℝ → ℝ} (d : ∀ u, HasDerivAt f (g u) u)
    (hf : Integrable f) (hg : Integrable g) (l : Tendsto f atBot (𝓝 0))
    (r : Tendsto f atTop (𝓝 0)) (k : ℝ) :
    (∫ u, g u*sine k u) = -k*∫ u, f u*cosine k u := by
  have j (u : ℝ) : HasDerivAt (fun u => f u*sine k u)
      (g u*sine k u+k*(f u*cosine k u)) u := by
    convert (d u).mul (sine_derivative k u) using 1; ring
  have w := integral_of_hasDerivAt_of_tendsto j
    ((sine_integrable hg k).add ((cosine_integrable hf k).const_mul k))
    (sine_limit l k) (sine_limit r k)
  rw [integral_add (sine_integrable hg k) ((cosine_integrable hf k).const_mul k),
    integral_const_mul,sub_zero] at w
  linarith

theorem by_parts_cosine {f g : ℝ → ℝ} (d : ∀ u, HasDerivAt f (g u) u)
    (hf : Integrable f) (hg : Integrable g) (l : Tendsto f atBot (𝓝 0))
    (r : Tendsto f atTop (𝓝 0)) (k : ℝ) :
    (∫ u, g u*cosine k u) = k*∫ u, f u*sine k u := by
  have j (u : ℝ) : HasDerivAt (fun u => f u*cosine k u)
      (g u*cosine k u-k*(f u*sine k u)) u := by
    convert (d u).mul (cosine_derivative k u) using 1; ring
  have w := integral_of_hasDerivAt_of_tendsto j
    ((cosine_integrable hg k).sub' ((sine_integrable hf k).const_mul k))
    (cosine_limit l k) (cosine_limit r k)
  rw [integral_sub (cosine_integrable hg k) ((sine_integrable hf k).const_mul k),
    integral_const_mul,sub_zero] at w
  linarith

theorem logistic_inverse (u : ℝ) : LogisticLaw.logit (sigmoid u) = u := by
  exact sigmoid_injective (LogisticLaw.inverse (RenyiMean.interior u))

theorem law_coordinate (f : ℝ → ℝ) (m : Measurable f) :
    (∫ u, f u ∂LogisticLaw.law) = ∫ u, density u*f u := by
  rw [LogisticLaw.law,integral_map LogisticLaw.measurable.aemeasurable m.aestronglyMeasurable]
  change (∫ t, f (LogisticLaw.logit t) ∂SpectrumCount.domain) = _
  rw [LogisticCoordinate.integral]
  simp_rw [logistic_inverse]

theorem density_transform {k : ℝ} (p : k ≠ 0) :
    (∫ u, density u * cosine k u) = π*k/sinh (π*k) := by
  rw [← law_coordinate (cosine k) (by unfold cosine; fun_prop)]
  exact (LogisticWindow.transform p).1

theorem scaled_transform {a k : ℝ} (p : 0 < a) (h : k ≠ 0) :
    (∫ u, a*density (a*u) * cosine k u) = π*(k/a)/sinh (π*(k/a)) := by
  have w := Measure.integral_comp_mul_left (fun u => density u * cosine (k/a) u) a
  rw [abs_of_pos (inv_pos.mpr p),density_transform (div_ne_zero h p.ne'),smul_eq_mul] at w
  have o : (fun u => density (a*u) * cosine (k/a) (a*u)) =
      (fun u => density (a*u)*cosine k u) := by
    funext u
    congr 1
    unfold cosine
    congr 1
    field_simp
  rw [o] at w
  have t : (fun u => a*density (a*u)*cosine k u) =
      (fun u => a*(density (a*u)*cosine k u)) := by funext u; ring
  rw [t,integral_const_mul,w,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]

theorem derivative_transform (k : ℝ) :
    HasDerivAt (fun v => ∫ u, density u * cosine v u)
      (∫ u, -density u*u*sine k u) k := by
  have m : Integrable (fun u => |density u*u|) := by
    simpa only [pow_one,Real.norm_eq_abs] using (density_finite 1).norm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v u => density u * cosine v u)
    (F' := fun v u => -density u*u*sine v u)
    (bound := fun u => |density u*u|) (s := univ) (x₀ := k)
    (by simp) (Eventually.of_forall (fun _ => by unfold density cosine; fun_prop))
    (cosine_integrable LogisticCoordinate.mass.1 k)
    (by unfold density sine; fun_prop) ?_ m ?_).2
  · filter_upwards [] with u v _
    simp only [Real.norm_eq_abs,abs_mul,abs_neg]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_sin_le_one _)
  · filter_upwards [] with u v _
    have j := (Real.hasDerivAt_cos (v*u)).comp v ((hasDerivAt_id' v).mul_const u)
    convert j.const_mul (density u) using 1
    · rfl
    · unfold sine
      ring

theorem derivative_transform_value {k : ℝ} (p : k ≠ 0) :
    (∫ u, -density u*u*sine k u) =
      (π*sinh (π*k)-(π*k)*(π*cosh (π*k)))/(sinh (π*k))^2 := by
  have e : sinh (π*k) ≠ 0 := fun q => (mul_ne_zero pi_ne_zero p) (sinh_eq_zero.mp q)
  have w := ((hasDerivAt_id' k).const_mul π).div
    ((Real.hasDerivAt_sinh (π*k)).comp k ((hasDerivAt_id' k).const_mul π)) e
  have f : HasDerivAt (fun v => π*v/sinh (π*v))
      ((π*sinh (π*k)-(π*k)*(π*cosh (π*k)))/(sinh (π*k))^2) k := by
    convert w using 1
    · rfl
    · simp only [Function.comp_apply,mul_one]; ring
  exact (derivative_transform k).unique (f.congr_of_eventuallyEq
    ((eventually_ne_nhds p).mono (fun v h => density_transform h)))

def fourier (α x : ℝ) :=
  if α = 1 then π^2*(x*cosh x-sinh x)/(x*(sinh x)^2)
  else π^2/(x*(1-α))*(α/sinh x-1/sinh (x/α))

theorem fourier_other {α k : ℝ} (p : 0 < α) (h : α ≠ 1) (w : k ≠ 0) :
    (∫ u, profile α u*cosine k u) = fourier α (π*k) := by
  have sf : Integrable (slope α) := by simpa using slope_finite p 0
  have a := by_parts_sine (profile_derivative (α:=α)) (RenyiMean.total p).1 sf
    (profile_limit p tendsto_abs_atBot_atTop) (profile_limit p tendsto_abs_atTop_atTop) k
  have b := by_parts_cosine (slope_derivative h) sf (slope_second_finite p)
    (slope_limit p tendsto_abs_atBot_atTop) (slope_limit p tendsto_abs_atTop_atTop) k
  rw [a] at b
  have eq : (∫ u, α*(α*density (α*u)-density u)/(1-α)*cosine k u) =
      α*(π*(k/α)/sinh (π*(k/α))-π*k/sinh (π*k))/(1-α) := by
    have e : (fun u => α*(α*density (α*u)-density u)/(1-α)*cosine k u) =
        fun u => (α*(α*density (α*u)*cosine k u-density u*cosine k u))/(1-α) := by
      funext u
      ring
    rw [e,integral_div,integral_const_mul,integral_sub
      (cosine_integrable ((scaled_density_finite p).const_mul α) k)
      (cosine_integrable LogisticCoordinate.mass.1 k),
      scaled_transform p w,density_transform w]
  rw [eq] at b
  have t : (∫ u, profile α u*cosine k u) =
      -(α*(π*(k/α)/sinh (π*(k/α))-π*k/sinh (π*k))/(1-α))/(k^2) := by
    apply (eq_div_iff (pow_ne_zero _ w)).mpr
    nlinarith only [b]
  rw [t,fourier,ite_eq_right h]
  rw [show π*k/α = π*(k/α) by ring]
  have sn : sinh (π*k) ≠ 0 := fun q => mul_ne_zero pi_ne_zero w (sinh_eq_zero.mp q)
  have sa : sinh (π*(k/α)) ≠ 0 := fun q =>
    mul_ne_zero pi_ne_zero (div_ne_zero w p.ne') (sinh_eq_zero.mp q)
  field_simp [p.ne',w,h,pi_ne_zero,sn,sa,sub_ne_zero.mpr h.symm]
  ring

theorem fourier_one {k : ℝ} (w : k ≠ 0) :
    (∫ u, profile 1 u*cosine k u) = fourier 1 (π*k) := by
  have sf : Integrable (slope 1) := by simpa using slope_finite zero_lt_one 0
  have a := by_parts_sine (profile_derivative (α:=1)) (RenyiMean.total zero_lt_one).1 sf
    (profile_limit zero_lt_one tendsto_abs_atBot_atTop)
    (profile_limit zero_lt_one tendsto_abs_atTop_atTop) k
  have e : (fun u => slope 1 u * sine k u) = fun u => -density u*u*sine k u := by
    funext u
    rw [slope,ite_eq_left rfl]
    ring
  rw [e,derivative_transform_value w] at a
  have j : (∫ u, profile 1 u*cosine k u) =
      -((π*sinh (π*k)-(π*k)*(π*cosh (π*k)))/(sinh (π*k))^2)/k := by
    apply (eq_div_iff w).mpr
    nlinarith only [a]
  rw [j,fourier,ite_eq_left rfl]
  have sn : sinh (π*k) ≠ 0 := fun q => mul_ne_zero pi_ne_zero w (sinh_eq_zero.mp q)
  field_simp [pi_ne_zero,w,sn]
  ring

theorem profile_transform {α x : ℝ} (p : 0 < α) (h : x ≠ 0) :
    (∫ u, profile α u*cosine (x/π) u) = fourier α x := by
  have j : π*(x/π) = x := by field_simp
  rcases eq_or_ne α 1 with e|e
  · subst α
    rw [fourier_one (div_ne_zero h pi_ne_zero),j]
  rw [fourier_other p e (div_ne_zero h pi_ne_zero),j]

theorem variance_transform {x : ℝ} (h : x ≠ 0) :
    (∫ u, density u*cosine (x/π) u) = x/sinh x := by
  rw [density_transform (div_ne_zero h pi_ne_zero),show π*(x/π) = x by field_simp]

end Continuum.ChordEntropy
