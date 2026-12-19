module

public import Lattice.CrossPolyCoefficient
public import Lattice.WarmCoefficient

/-! Polynomial identification and entropy transfer for the polyhedral area functional. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus Polynomial
open scoped Classical Polynomial InnerProductSpace Lattice.Symbol Lattice.Angular
open Continuum.Directions (width Sphere)
open Continuum.Renyi (entropy)
open Lattice.Atoms Lattice.Symbol
open Lattice.WarmBoundary
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {U : Set (EuclideanSpace ℝ d)}
variable {a : UnitAddTorus d → ℝ} {f g : ℝ → ℝ} {u v ε : ℝ}

theorem directional_polynomial_integrable (ha : Continuous a) (hm : PowerMoments a)
    (p : ℝ[X]) (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U) :
    Integrable (directional a p.eval) (area A) := by
  have e := funext (directional_polynomial ha hm p)
  rw [e]
  exact integrable_finsetSum _ (fun k _ => (directional_monomial_integrable ha hm k A op bnd).const_mul _)

theorem B_polynomial (ha : Continuous a) (hm : PowerMoments a) (p : ℝ[X]) (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U) :
    B a p.eval A = ∑ n ∈ p.support, p.coeff n * B a (fun x => x^n) A := by
  unfold B
  simp_rw [directional_polynomial ha hm p]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro k _
    exact (directional_monomial_integrable ha hm k A op bnd).const_mul _

theorem B_variance_nonneg (A : Cover U) : 0 ≤ B a LayerTransfer.variance A :=
  integral_nonneg (variance_directional_nonneg a)

theorem B_variance_formula (ha : Continuous a) (hM : FirstMoment a) (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U) :
    B a LayerTransfer.variance A =
      (∑' k : d → ℤ, (Symbol.coeff a k * Symbol.coeff a (-k)) *
        (width (halfArea A) (vec k) : ℂ)).re := by
  unfold B
  rw [variance_directional ha hM]
  exact normalSeries_integral A op bnd (mixed_moment hM hM)

theorem B_sub (ha : Continuous a) (hM : FirstMoment a) (huv : u ≤ v)
    (hf : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 f t)
    (hg : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 g t)
    (hr : ∀ x, a x ∈ Icc u v) (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U) :
    B a (fun x => f x-g x) A = B a f A - B a g A := by
  let := area_finite A op bnd
  unfold B
  have he : directional a (fun x => f x-g x) =
      fun y => directional a f y-directional a g y :=
    funext (directional_sub ha hM huv hf hg hr)
  rw [he, integral_sub
    (directional_integrable_of_smooth ha hM huv hf hr (area A))
    (directional_integrable_of_smooth ha hM huv hg hr (area A))]

theorem B_bound_of_taylor (ha : Continuous a) (hM : FirstMoment a) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) (hr : ∀ x, a x ∈ Icc u v)
    (hε : 0 ≤ ε) (ht : WarmU.TaylorBound f u v ε) (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U) :
    |B a f A| ≤ ε * B a LayerTransfer.variance A := by
  let := area_finite A op bnd
  let σ := area A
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
    (A : Cover U) (op : IsOpen U) (bnd : Bornology.IsBounded U) :
    |B a (Continuum.Renyi.entropy α) A - B a p.eval A| ≤ ε * B a LayerTransfer.variance A := by
  have huv : u ≤ v := (hr 0).1.trans (hr 0).2
  have hf (t : ℝ) (h : t ∈ Icc u v) :
      ContDiffAt ℝ 2 (Continuum.Renyi.entropy α) t :=
    (WarmCosine.entropy_smooth α ⟨hu.trans_le h.1,h.2.trans_lt hv⟩).of_le
      (by norm_num [WarmCosine.smoothOrder])
  have hg (t : ℝ) (_ : t ∈ Icc u v) : ContDiffAt ℝ 2 p.eval t :=
    (WarmApprox.polynomial_smooth p 2).contDiffAt
  rw [← B_sub ha hM huv hf hg hr A op bnd]
  exact B_bound_of_taylor ha hM huv
    (fun t ht => ((hf t ht).sub (hg t ht)).continuousAt.continuousWithinAt) hr hε ht A op bnd

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.entropy_approx_bound
