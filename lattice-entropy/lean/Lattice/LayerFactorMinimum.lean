module

public import Lattice.LayerFactorSupport

/-!
# Real quadratic minimisation for a finite Fourier symbol

The strict lower-half-space can be eliminated in one step. The
exponential of the lower frequency part is an invertible change of
variable on the affine space. The tangent exponential separates the
layer and lower half-space, so the minimum is exactly the layer form.
-/

@[expose] public section
noncomputable section
open scoped lp ENNReal ComplexConjugate InnerProductSpace Classical
open Set Filter Topology ContinuousLinearMap InnerProductSpace
open NormedSpace (exp)
namespace Lattice.LayerFactor

variable {G : Type*}

theorem adjoint_exp (A : Operator G) : adjoint (exp A) = exp (adjoint A) := by
  simpa only [ContinuousLinearMap.star_eq_adjoint] using NormedSpace.star_exp A

theorem adjoint_real_scale (A : Operator G) (r : ℝ) :
    adjoint ((r:ℂ) • A) = (r:ℂ) • adjoint A := by
  rw [map_smulₛₗ]
  change conj (r:ℂ) • adjoint A = _
  rw [Complex.conj_ofReal]

theorem exp_nonnegative {A : Operator G} (ha : adjoint A = A) (x : Space G) :
    0 ≤ (⟪x,exp A x⟫_ℂ).re := by
  let _ : NormedAlgebra ℚ (Operator G) := NormedAlgebra.restrictScalars ℚ ℂ _
  let B : Operator G := ((1/2:ℝ):ℂ) • A
  have hb : adjoint B = B := by dsimp only [B]; rw [adjoint_real_scale,ha]
  have sum : B+B=A := by
    apply ContinuousLinearMap.ext
    intro f
    change ((1/2:ℝ):ℂ) • A f + ((1/2:ℝ):ℂ) • A f = A f
    rw [← add_smul,← Complex.ofReal_add,show (1/2:ℝ)+1/2=1 by norm_num,Complex.ofReal_one,one_smul]
  have h : exp A = adjoint (exp B) * exp B := by
    rw [adjoint_exp,hb,← NormedSpace.exp_add_of_commute (Commute.refl B),sum]
  rw [h,mul_apply_eq_comp,adjoint_inner_right]
  change 0 ≤ RCLike.re ⟪exp B x,exp B x⟫_ℂ
  rw [inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem supported_inner_zero {S T : Set G} {x y : Space G} (hd : Disjoint S T)
    (hx : Supported S x) (hy : Supported T y) : ⟪x,y⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  have e : (fun i => ⟪x i,y i⟫_ℂ) = fun _ => 0 := by
    funext i
    by_cases hi : i ∈ S
    · rw [hy i (fun h => Set.disjoint_left.mp hd hi h),inner_zero_right]
    · rw [hx i hi,inner_zero_left]
  rw [e,tsum_zero]

theorem commute_supported {S : Set G} {A : Operator G} (h : Commute (SiteMask.mask S) A)
    {x : Space G} (hx : Supported S x) : Supported S (A x) := by
  apply supported_mask.mpr
  rw [← mul_apply_eq_comp,h.eq,mul_apply_eq_comp,supported_mask.mp hx]

variable [AddCommGroup G]

theorem strict_layer_disjoint (φ : G →+ ℝ) : Disjoint (strict φ) (layer φ) := by
  apply Set.disjoint_left.mpr
  intro i hi hj
  change φ i < 0 at hi
  change φ i = 0 at hj
  rw [hj] at hi
  exact (lt_irrefl _) hi

theorem exp_tangent_strict (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (z : ℂ)
    {x : Space G} (hx : Supported (strict φ) x) :
    Supported (strict φ) (exp (z • tangent φ S w) x) :=
  commute_supported (tangent_exp_commute φ S w z (Iio 0)) hx

theorem exp_tangent_layer (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ) (z : ℂ)
    {x : Space G} (hx : Supported (layer φ) x) :
    Supported (layer φ) (exp (z • tangent φ S w) x) :=
  commute_supported (tangent_exp_commute φ S w z {0}) hx

theorem real_factor (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    (outside : ∀ h ∉ S, w h = 0) (hermitian : ∀ h, w (-h) = conj (w h)) (r : ℝ) :
    exp ((r:ℂ) • convolution S w) = adjoint (exp ((r:ℂ) • lower φ S w)) *
      exp ((r:ℂ) • tangent φ S w) * exp ((r:ℂ) • lower φ S w) := by
  rw [adjoint_exp,adjoint_real_scale,exp_split φ S w outside hermitian]

/-- Exact minimum of the real exponential quadratic form on the affine
space through a layer vector x. The minimiser is the inverse lower factor
applied to x, and the minimum is the tangent exponential form. -/
theorem minimum (φ : G →+ ℝ) (S : Finset G) (w : G → ℂ)
    (outside : ∀ h ∉ S, w h = 0) (hermitian : ∀ h, w (-h) = conj (w h)) (r : ℝ)
    {x : Space G} (hx : Supported (layer φ) x) :
    ∃ y : Space G, Supported (strict φ) (y-x) ∧
      (⟪y,exp ((r:ℂ) • convolution S w) y⟫_ℂ).re =
        (⟪x,exp ((r:ℂ) • tangent φ S w) x⟫_ℂ).re ∧
      ∀ v : Space G, Supported (strict φ) (v-x) →
        (⟪x,exp ((r:ℂ) • tangent φ S w) x⟫_ℂ).re ≤
          (⟪v,exp ((r:ℂ) • convolution S w) v⟫_ℂ).re := by
  let A := (r:ℂ) • lower φ S w
  let V := exp A
  let C := exp ((r:ℂ) • tangent φ S w)
  have form (v : Space G) :
      ⟪v,exp ((r:ℂ) • convolution S w) v⟫_ℂ = ⟪V v,C (V v)⟫_ℂ := by
    rw [real_factor φ S w outside hermitian, mul_apply_eq_comp,mul_apply_eq_comp,adjoint_inner_right]
  let y := exp (-A) x
  have vy : V y = x := by
    change exp A (exp (-A) x) = x
    rw [← mul_apply_eq_comp,(exp_inverse A).2]
    rfl
  refine ⟨y,?_,?_,?_⟩
  · apply (lower_exp_affine φ S w (r:ℂ) (supported_mono (layer_subset φ) hx) y).mpr
    change Supported (strict φ) (V y-x)
    rw [vy,sub_self]
    exact fun i hi => rfl
  · rw [form,vy]
  · intro v hv
    let n := V v-x
    have hn : Supported (strict φ) n :=
      (lower_exp_affine φ S w (r:ℂ) (supported_mono (layer_subset φ) hx) v).mp hv
    have cross₁ : ⟪n,C x⟫_ℂ = 0 := supported_inner_zero (strict_layer_disjoint φ) hn
      (exp_tangent_layer φ S w (r:ℂ) hx)
    have cross₂ : ⟪x,C n⟫_ℂ = 0 := supported_inner_zero (strict_layer_disjoint φ).symm hx
      (exp_tangent_strict φ S w (r:ℂ) hn)
    have pos : 0 ≤ (⟪n,C n⟫_ℂ).re := exp_nonnegative
      (by rw [adjoint_real_scale,tangent_selfAdjoint φ S w outside hermitian]) n
    rw [form,show V v = x+n by dsimp [n]; abel,map_add,inner_add_left,inner_add_right,inner_add_right,
      cross₁,cross₂,add_zero,zero_add,Complex.add_re]
    exact le_add_of_nonneg_right pos

end Lattice.LayerFactor
