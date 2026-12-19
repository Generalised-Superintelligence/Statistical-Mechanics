module

public import Continuum.ChordEntropyFourier
public import Continuum.ChordDensity

/-!
# Evaluation of the logistic spectral-shift coefficients

The cubic bound on the primitive makes the exchange of integrals
absolute. Integrating by parts in the logistic coordinate then
replaces the primitive by the Fourier transform minus the mean.
This gives a convergent integral for every positive Rényi order,
including order one, and for the variance test.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open Continuum.LogisticLaw (density)
open Continuum.RenyiMean (profile)
open Continuum.VarianceResolvent (variance)
open Continuum.ShiftIntegral (coefficient)
open Continuum.SpectrumCount (domain)
open Continuum.ChordDensity (eta primitive)
namespace Continuum.ChordEntropy

theorem linear_limit_profile {α : ℝ} (p : 0 < α) {l : Filter ℝ} (h : Tendsto abs l atTop) :
    Tendsto (fun u => u*profile α u) l (𝓝 0) := by
  have v := (LogisticCoordinate.decay p h).neg
  simpa only [neg_zero,neg_mul,neg_neg] using v

theorem linear_limit_density {l : Filter ℝ} (h : Tendsto abs l atTop) :
    Tendsto (fun u => u*density u) l (𝓝 0) := by
  refine squeeze_zero_norm (fun u => ?_) (weight_limit zero_lt_one 1 h)
  rw [Real.norm_eq_abs,abs_mul,tailWeight,pow_one,neg_one_mul]
  exact mul_le_mul_of_nonneg_left (density_bound u) (abs_nonneg _)

theorem by_parts_linear {f g : ℝ → ℝ} (d : ∀ u, HasDerivAt f (g u) u)
    (hf : Integrable f) (hg : Integrable (fun u => g u*u))
    (l : Tendsto (fun u => u*f u) atBot (𝓝 0))
    (r : Tendsto (fun u => u*f u) atTop (𝓝 0)) :
    (∫ u, g u*u) = -(∫ u, f u) := by
  have j (u : ℝ) : HasDerivAt (fun u => u*f u) (f u+g u*u) u := by
    convert (hasDerivAt_id' u).mul (d u) using 1; ring
  have w := integral_of_hasDerivAt_of_tendsto j (hf.add hg) l r
  rw [integral_add hf hg,sub_zero] at w
  linarith

theorem primitive_integral {f g : ℝ → ℝ} (d : ∀ u, HasDerivAt f (g u) u)
    (hf : Integrable f) (hg : Integrable g) (m : Integrable (fun u => g u*u))
    (l : Tendsto f atBot (𝓝 0)) (r : Tendsto f atTop (𝓝 0))
    (l' : Tendsto (fun u => u*f u) atBot (𝓝 0))
    (r' : Tendsto (fun u => u*f u) atTop (𝓝 0))
    {x : ℝ} (p : 0 < x) :
    (∫ u, g u * primitive x u) =
      ((∫ u, f u * cosine (x/π) u)-(∫ u, f u))/sinh x := by
  have eq : (fun u => g u*primitive x u) = fun u =>
      (g u*u-(π/x)*(g u*sine (x/π) u))/sinh x := by
    funext u
    unfold primitive sine
    ring
  rw [eq,integral_div,integral_sub m ((sine_integrable hg (x/π)).const_mul (π/x)),
    integral_const_mul,by_parts_linear d hf m l' r',
    by_parts_sine d hf hg l r]
  have e : π/x*(x/π) = 1 := by field_simp [p.ne',pi_ne_zero]
  rw [show π/x*(-(x/π)*(∫ u, f u*cosine (x/π) u)) =
    -(π/x*(x/π))*(∫ u, f u*cosine (x/π) u) by ring,e]
  ring

theorem coordinate_derivative {f h g : ℝ → ℝ}
    (equ : ∀ u, h u = f (sigmoid u))
    (df : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f t)
    (dh : ∀ u, HasDerivAt h (g u) u) (u : ℝ) :
    deriv f (sigmoid u)*density u = g u := by
  have j := ((df _ (RenyiMean.interior u)).hasDerivAt.comp u (Real.hasDerivAt_sigmoid u))
  have e : HasDerivAt h (deriv f (sigmoid u)*density u) u := by
    convert j using 1
    · funext x
      exact equ x
    · rfl
  exact e.unique (dh u)

theorem coefficient_formula {f h g : ℝ → ℝ}
    (equ : ∀ u, h u = f (sigmoid u))
    (df : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f t)
    (dh : ∀ u, HasDerivAt h (g u) u)
    (hh : Integrable h) (hg : Integrable g)
    (hm : Integrable (fun u => g u*u)) (hm3 : Integrable (fun u => g u*u^3))
    (l : Tendsto h atBot (𝓝 0)) (r : Tendsto h atTop (𝓝 0))
    (l' : Tendsto (fun u => u*h u) atBot (𝓝 0))
    (r' : Tendsto (fun u => u*h u) atTop (𝓝 0)) :
    IntegrableOn (fun x => ((∫ u, h u*cosine (x/π) u)-(∫ u,h u))/sinh x) (Ioi 0) ∧
    coefficient domain ChordDensity.density f =
      Complex.ofReal ((1/π^2) * ∫ x in Ioi 0,
        ((∫ u, h u*cosine (x/π) u)-(∫ u,h u))/sinh x) := by
  obtain ⟨_,e,j⟩ := ChordDensity.exchange g hg hm3
  have w : (fun x => ∫ u, g u*primitive x u) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun x => ((∫ u, h u*cosine (x/π) u)-(∫ u,h u))/sinh x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x k
    exact primitive_integral dh hh hg hm l r l' r' k
  refine ⟨e.congr w,?_⟩
  rw [ChordDensity.transfer]
  simp_rw [coordinate_derivative equ df dh]
  rw [j,integral_congr_ae w]

theorem entropy_integral {α : ℝ} (p : 0 < α) :
    IntegrableOn (fun x => (fourier α x-RenyiMean.value α)/sinh x) (Ioi 0) ∧
    coefficient domain ChordDensity.density (Renyi.entropy α) =
      Complex.ofReal ((1/π^2) * ∫ x in Ioi 0, (fourier α x-RenyiMean.value α)/sinh x) := by
  have a : Integrable (slope α) := by simpa using slope_finite p 0
  have b : Integrable (fun u => slope α u*u) := by simpa using slope_finite p 1
  have ⟨e,j⟩ := coefficient_formula (h := profile α) (g := slope α)
    (fun _ => rfl)
    (fun _ k => TestDerivative.entropy k α)
    profile_derivative (RenyiMean.total p).1 a b (slope_finite p 3)
    (profile_limit p tendsto_abs_atBot_atTop) (profile_limit p tendsto_abs_atTop_atTop)
    (linear_limit_profile p tendsto_abs_atBot_atTop) (linear_limit_profile p tendsto_abs_atTop_atTop)
  have w : (fun x => ((∫ u, profile α u*cosine (x/π) u)-(∫ u,profile α u))/sinh x) =ᵐ[
      volume.restrict (Ioi (0:ℝ))] fun x => (fourier α x-RenyiMean.value α)/sinh x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x k
    rw [profile_transform p (ne_of_gt k),(RenyiMean.total p).2]
  exact ⟨e.congr w,by rw [j,integral_congr_ae w]⟩

theorem variance_integral :
    IntegrableOn (fun x => (x/sinh x-1)/sinh x) (Ioi 0) ∧
    coefficient domain ChordDensity.density variance =
      Complex.ofReal ((1/π^2) * ∫ x in Ioi 0, (x/sinh x-1)/sinh x) := by
  have a : Integrable (fun u => density u*(1-2*sigmoid u)) := by
    simpa using density_slope_finite 0
  have b : Integrable (fun u => density u*(1-2*sigmoid u)*u) := by
    simpa using density_slope_finite 1
  have ⟨e,j⟩ := coefficient_formula (f := variance) (h := density)
    (g := fun u => density u*(1-2*sigmoid u))
    (fun _ => rfl)
    (fun _ _ => by unfold variance; fun_prop)
    density_derivative LogisticCoordinate.mass.1 a b (density_slope_finite 3)
    (density_limit tendsto_abs_atBot_atTop) (density_limit tendsto_abs_atTop_atTop)
    (linear_limit_density tendsto_abs_atBot_atTop) (linear_limit_density tendsto_abs_atTop_atTop)
  have w : (fun x => ((∫ u, density u*cosine (x/π) u)-(∫ u,density u))/sinh x) =ᵐ[
      volume.restrict (Ioi (0:ℝ))] fun x => (x/sinh x-1)/sinh x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x k
    rw [variance_transform (ne_of_gt k),LogisticCoordinate.mass.2]
  exact ⟨e.congr w,by rw [j,integral_congr_ae w]⟩

#print axioms entropy_integral
#print axioms variance_integral

end Continuum.ChordEntropy
