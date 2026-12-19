module

public import Lattice.WarmBoundaryApproxCore

@[expose] public section
noncomputable section

open MeasureTheory Set UnitAddTorus Real
open scoped Classical Lattice.Symbol Lattice.Angular Polynomial
open Continuum.Directions Continuum.GraphWindow Continuum.GraphWeights
open Lattice.Atoms
namespace Lattice.WarmBoundary

variable {d : Type*} [Fintype d]
variable {a : UnitAddTorus d → ℝ} {f g : ℝ → ℝ} {u v ε : ℝ}

theorem density_integrable_of_taylor (ha : Continuous a) (hM : FirstMoment a) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) (hr : ∀ x, a x ∈ Icc u v)
    (hε : 0 ≤ ε) (ht : WarmU.TaylorBound f u v ε) (y : Sphere (EuclideanSpace ℝ d)) :
    Integrable (density a f y) := by
  apply ((variance_density_integrable ha hM y).const_mul ε).mono'
  · exact ((measurable_density ha huv hf hr).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      exact density_bound_of_taylor ha huv hf hr hε ht y t

theorem directional_bound_of_taylor (ha : Continuous a) (hM : FirstMoment a) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) (hr : ∀ x, a x ∈ Icc u v)
    (hε : 0 ≤ ε) (ht : WarmU.TaylorBound f u v ε) (y : Sphere (EuclideanSpace ℝ d)) :
    |directional a f y| ≤ ε * directional a LayerTransfer.variance y := by
  unfold directional
  calc
    _ ≤ ∫ t, |density a f y t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (density a f y)
    _ ≤ ∫ t, ε * density a LayerTransfer.variance y t :=
      integral_mono (density_integrable_of_taylor ha hM huv hf hr hε ht y).abs
        ((variance_density_integrable ha hM y).const_mul ε)
        (density_bound_of_taylor ha huv hf hr hε ht y)
    _ = _ := integral_const_mul _ _

theorem directional_integrable_of_taylor (ha : Continuous a) (hM : FirstMoment a) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) (hr : ∀ x, a x ∈ Icc u v)
    (hε : 0 ≤ ε) (ht : WarmU.TaylorBound f u v ε)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ] :
    Integrable (directional a f) σ := by
  apply ((variance_directional_integrable ha hM σ).const_mul ε).mono'
    (measurable_directional ha huv hf hr).aestronglyMeasurable
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]
    exact directional_bound_of_taylor ha hM huv hf hr hε ht y

omit [Fintype d] in
theorem smooth_taylor (hf : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 f t) :
    ∃ C : ℝ, 0 ≤ C ∧ WarmU.TaylorBound f u v C := by
  have h₂ : ContinuousOn (deriv (deriv f)) (Icc u v) := by
    intro t ht
    exact (((hf t ht).derivWithin (m:=1) (by norm_num)).derivWithin (m:=0)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy => ?_⟩
  apply WarmApprox.taylor_bound hf (le_max_right _ _)
    (fun t ht => by rw [← Real.norm_eq_abs]; exact (hC t ht).trans (le_max_left _ _)) hx hy

theorem U_pair_integrable_of_smooth (ha : Continuous a) (huv : u ≤ v)
    (hf : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 f t) (hr : ∀ x, a x ∈ Icc u v)
    (z : UnitAddTorus d) : Integrable (fun x => WarmU.U f (a x) (a (x+z))) := by
  obtain ⟨C,hC,hT⟩ := smooth_taylor hf
  exact U_pair_integrable ha huv
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) hr hC hT z

theorem density_integrable_of_smooth (ha : Continuous a) (hM : FirstMoment a) (huv : u ≤ v)
    (hf : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 f t) (hr : ∀ x, a x ∈ Icc u v)
    (y : Sphere (EuclideanSpace ℝ d)) : Integrable (density a f y) := by
  obtain ⟨C,hC,hT⟩ := smooth_taylor hf
  exact density_integrable_of_taylor ha hM huv
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) hr hC hT y

theorem directional_integrable_of_smooth (ha : Continuous a) (hM : FirstMoment a) (huv : u ≤ v)
    (hf : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 f t) (hr : ∀ x, a x ∈ Icc u v)
    (σ : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure σ] :
    Integrable (directional a f) σ := by
  obtain ⟨C,hC,hT⟩ := smooth_taylor hf
  exact directional_integrable_of_taylor ha hM huv
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) hr hC hT σ

theorem density_sub (ha : Continuous a) (huv : u ≤ v)
    (hf : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 f t)
    (hg : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 g t)
    (hr : ∀ x, a x ∈ Icc u v) (y : Sphere (EuclideanSpace ℝ d)) (t : ℝ) :
    density a (fun x => f x-g x) y t = density a f y t - density a g y t := by
  let z := Angular.rotate (t • (y : EuclideanSpace ℝ d))
  have he (x : UnitAddTorus d) :
      WarmU.U (fun x => f x-g x) (a x) (a (x+z)) =
        WarmU.U f (a x) (a (x+z)) - WarmU.U g (a x) (a (x+z)) :=
    WarmU.U_sub (WarmU.integrable hf (hr _) (hr _)) (WarmU.integrable hg (hr _) (hr _))
  unfold density
  change (∫ x, WarmU.U (fun x => f x-g x) (a x) (a (x+z))) / _ =
    (∫ x, WarmU.U f (a x) (a (x+z))) / _ - (∫ x, WarmU.U g (a x) (a (x+z))) / _
  simp_rw [he]
  rw [integral_sub (U_pair_integrable_of_smooth ha huv hf hr z)
    (U_pair_integrable_of_smooth ha huv hg hr z), sub_div]

theorem directional_sub (ha : Continuous a) (hM : FirstMoment a) (huv : u ≤ v)
    (hf : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 f t)
    (hg : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 g t)
    (hr : ∀ x, a x ∈ Icc u v) (y : Sphere (EuclideanSpace ℝ d)) :
    directional a (fun x => f x-g x) y = directional a f y - directional a g y := by
  unfold directional
  have he : density a (fun x => f x-g x) y =
      fun t => density a f y t-density a g y t :=
    funext (density_sub ha huv hf hg hr y)
  rw [he, integral_sub (density_integrable_of_smooth ha hM huv hf hr y)
    (density_integrable_of_smooth ha hM huv hg hr y)]

variable {D : Set (d → ℝ)} {S : Finset (Patch (region D))}

theorem B_variance_nonneg (A : Partition S) : 0 ≤ B a LayerTransfer.variance A :=
  integral_nonneg (variance_directional_nonneg a)

theorem B_variance_formula (ha : Continuous a) (hM : FirstMoment a) (A : Partition S) :
    B a LayerTransfer.variance A =
      (∑' k : d → ℤ, (Symbol.coeff a k * Symbol.coeff a (-k)) *
        (width (Lattice.ColdVariance.halfArea A) (vec k) : ℂ)).re := by
  unfold B
  rw [variance_directional ha hM]
  exact normalSeries_integral A (mixed_moment hM hM)

theorem B_sub (ha : Continuous a) (hM : FirstMoment a) (huv : u ≤ v)
    (hf : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 f t)
    (hg : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 g t)
    (hr : ∀ x, a x ∈ Icc u v) (A : Partition S) :
    B a (fun x => f x-g x) A = B a f A - B a g A := by
  unfold B
  have he : directional a (fun x => f x-g x) =
      fun y => directional a f y-directional a g y :=
    funext (directional_sub ha hM huv hf hg hr)
  rw [he, integral_sub
    (directional_integrable_of_smooth ha hM huv hf hr (Continuum.GraphArea.area A))
    (directional_integrable_of_smooth ha hM huv hg hr (Continuum.GraphArea.area A))]

theorem B_bound_of_taylor (ha : Continuous a) (hM : FirstMoment a) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) (hr : ∀ x, a x ∈ Icc u v)
    (hε : 0 ≤ ε) (ht : WarmU.TaylorBound f u v ε) (A : Partition S) :
    |B a f A| ≤ ε * B a LayerTransfer.variance A := by
  let σ := Continuum.GraphArea.area A
  unfold B
  calc
    _ ≤ ∫ y, |directional a f y| ∂σ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (directional a f)
    _ ≤ ∫ y, ε * directional a LayerTransfer.variance y ∂σ :=
      integral_mono (directional_integrable_of_taylor ha hM huv hf hr hε ht σ).abs
        ((variance_directional_integrable ha hM σ).const_mul ε)
        (directional_bound_of_taylor ha hM huv hf hr hε ht)
    _ = _ := integral_const_mul _ _

/-- Quadratic Taylor approximation of the scalar entropy controls the
fully integrated boundary error with the same excess-variance functional. -/
theorem entropy_approx_bound (ha : Continuous a) (hM : FirstMoment a)
    (hu : 0 < u) (hv : v < 1) (hr : ∀ x, a x ∈ Icc u v)
    (hε : 0 ≤ ε) {α : ℝ} {p : Polynomial ℝ}
    (ht : WarmJensen.TaylorBound (fun x => Continuum.Renyi.entropy α x-p.eval x)
      (deriv (fun x => Continuum.Renyi.entropy α x-p.eval x)) u v ε)
    (A : Partition S) :
    |B a (Continuum.Renyi.entropy α) A - B a p.eval A| ≤ ε * B a LayerTransfer.variance A := by
  have huv : u ≤ v := (hr 0).1.trans (hr 0).2
  have hf (t : ℝ) (h : t ∈ Icc u v) :
      ContDiffAt ℝ 2 (Continuum.Renyi.entropy α) t :=
    (WarmCosine.entropy_smooth α ⟨hu.trans_le h.1,h.2.trans_lt hv⟩).of_le
      (by norm_num [WarmCosine.smoothOrder])
  have hg (t : ℝ) (_ : t ∈ Icc u v) : ContDiffAt ℝ 2 p.eval t :=
    (WarmApprox.polynomial_smooth p 2).contDiffAt
  rw [← B_sub ha hM huv hf hg hr A]
  exact B_bound_of_taylor ha hM huv
    (fun t ht => ((hf t ht).sub (hg t ht)).continuousAt.continuousWithinAt) hr hε ht A

end Lattice.WarmBoundary
