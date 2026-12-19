module

public import Lattice.CrossPolyVariation
public import Continuum.TangentMeasure

/-!
# The half-area cosine law for regular-open polyhedral windows
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ENNReal
open Continuum.Directions (Sphere width Models)
open Continuum.SpectralBody (angular)
open Continuum.Cosine (deficit)
open Continuum.Dilation (loss)
open Lattice.SamplingPoly
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {U : Set (E d)} (C : Cover U)

def halfArea : Measure (Sphere (E d)) :=
  (2:ℝ≥0∞)⁻¹ • area C

theorem halfArea_finite (op : IsOpen U) (bnd : Bornology.IsBounded U) : IsFiniteMeasure (halfArea C) := by
  let := area_finite C op bnd
  constructor
  rw [halfArea,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (by norm_num)).lt_top (measure_lt_top _ _)

def positiveWidth (x : E d) : ℝ :=
  ∫ u : Sphere (E d), max 0 ⟪(u:E d),x⟫_ℝ ∂area C

theorem positiveWidth_integrable (op : IsOpen U) (bnd : Bornology.IsBounded U) (x : E d) :
    Integrable (fun u : Sphere (E d) => max 0 ⟪(u:E d),x⟫_ℝ) (area C) := by
  let := area_finite C op bnd
  exact (continuous_const.max (continuous_subtype_val.inner continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem positiveWidth_scale (x : E d) {t : ℝ} (ht : 0 ≤ t) :
    positiveWidth C (t • x) = t*positiveWidth C x := by
  rw [positiveWidth,positiveWidth,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    change max 0 ⟪(u:E d),t • x⟫_ℝ = t * max 0 ⟪(u:E d),x⟫_ℝ
    rw [real_inner_smul_right,mul_max_of_nonneg 0 _ ht,mul_zero]

theorem half_width (op : IsOpen U) (bnd : Bornology.IsBounded U) (x : E d) :
    width (halfArea C) x = (positiveWidth C x + positiveWidth C (-x))/2 := by
  rw [width,halfArea,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul,
    positiveWidth,positiveWidth,← integral_add (positiveWidth_integrable C op bnd x)
      (positiveWidth_integrable C op bnd (-x)),div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  change |⟪(u:E d),x⟫_ℝ| = max 0 ⟪(u:E d),x⟫_ℝ + max 0 ⟪(u:E d),-x⟫_ℝ
  rw [inner_neg_right]
  by_cases h : 0 ≤ ⟪(u:E d),x⟫_ℝ
  · rw [abs_of_nonneg h,max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]
  · have h' := le_of_not_ge h
    rw [abs_of_nonpos h',max_eq_left h',max_eq_right (neg_nonneg.mpr h'),zero_add]

theorem peak_singleton (v : E d) (u : Sphere (E d)) :
    MultiLoss.peak {v} u = max 0 ⟪(u:E d),v⟫_ℝ := by
  unfold MultiLoss.peak
  refine le_antisymm (MultiLoss.maximum_le _ _ (le_max_left _ _) ?_) (max_le
    (MultiLoss.maximum_nonneg _ _) (MultiLoss.le_maximum _ _ (Finset.mem_singleton_self _)))
  intro w hw
  rw [Finset.mem_singleton.mp hw]
  exact le_max_right _ _

theorem positiveWidth_singleton (v : E d) :
    (∫ u, MultiLoss.peak {v} u ∂area C) = positiveWidth C v := by
  apply integral_congr_ae
  exact ae_of_all _ (peak_singleton v)

theorem loss_singleton (v : E d) (t : ℝ) :
    MultiLoss.loss U (({v} : Finset (E d)).image (fun w => t • w)) =
      loss volume U (t • v) := by
  rw [MultiLoss.loss,scaled_exit_union,Finset.set_biUnion_singleton]
  rfl

theorem small_positive (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E d, ‖x‖ ≤ 1 →
      |loss volume U x-positiveWidth C x| ≤ K*‖x‖^2 := by
  obtain ⟨K,hK,h⟩ := uniform_loss C op bnd regular (by norm_num : 0 < (1:ℝ))
  refine ⟨K,hK,?_⟩
  intro x hx
  by_cases z : x = 0
  · subst x
    simp [loss,Continuum.Dilation.leave,positiveWidth]
  let t := ‖x‖
  let v := t⁻¹ • x
  have ht : 0 < t := norm_pos_iff.mpr z
  have hv : ‖v‖ = 1 := by
    rw [show v = t⁻¹ • x from rfl,norm_smul_of_nonneg (inv_pos.mpr ht).le]
    exact inv_mul_cancel₀ ht.ne'
  have hv₁ : ∀ w ∈ ({v} : Finset (E d)), ‖w‖ ≤ 1 := by
    intro w hw
    rw [Finset.mem_singleton.mp hw,hv]
  have e : t • v = x := smul_inv_smul₀ ht.ne' x
  have hh := h t ht hx {v} hv₁
  rw [loss_singleton,positiveWidth_singleton,← positiveWidth_scale C v ht.le,e] at hh
  exact hh

theorem loss_even (op : IsOpen U) (bnd : Bornology.IsBounded U) (x : E d) :
    loss volume U (-x) = loss volume U x := by
  rw [← Continuum.SpectralBody.deficit_eq op.measurableSet bnd.measure_lt_top,
    ← Continuum.SpectralBody.deficit_eq op.measurableSet bnd.measure_lt_top]
  simp only [deficit,Continuum.Cosine.cost,inner_neg_right,Real.cos_neg]

theorem small_width (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E d, ‖x‖ ≤ 1 →
      |loss volume U x-width (halfArea C) x| ≤ K*‖x‖^2 := by
  obtain ⟨K,hK,h⟩ := small_positive C op bnd regular
  refine ⟨K,hK,fun x hx => ?_⟩
  have e₁ := abs_le.mp (h x hx)
  have e₂ := h (-x) (by rwa [norm_neg])
  rw [loss_even op bnd x,norm_neg] at e₂
  have e := abs_le.mp e₂
  rw [half_width C op bnd,abs_le]
  constructor <;> linarith [e₁.1,e₁.2,e.1,e.2]

theorem width_bound (op : IsOpen U) (bnd : Bornology.IsBounded U) (x : E d) :
    |width (halfArea C) x| ≤ ‖x‖*(halfArea C).real univ := by
  let := halfArea_finite C op bnd
  rw [width,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs,abs_abs]
    exact Continuum.Directions.projection u x)

theorem spectral_models (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) :
    ∃ M : ℝ, Models (angular U) (halfArea C) M := by
  have flat : FlatBoundary U := ⟨C.F,C.unit,fun x hx => C.contains x hx⟩
  obtain ⟨A,hA,bA⟩ := one_linear_bound bnd flat
  obtain ⟨K,hK,bK⟩ := small_width C op bnd regular
  let W := (halfArea C).real univ
  let M := A+K+W
  have hW : 0 ≤ W := measureReal_nonneg
  refine ⟨M,⟨by dsimp [M]; positivity,?_,?_⟩⟩
  · intro x y
    rw [Continuum.SpectralBody.deficit_eq op.measurableSet bnd.measure_lt_top,
      Continuum.SpectralBody.deficit_eq op.measurableSet bnd.measure_lt_top,abs_le]
    have p := Continuum.ConvexSpectrum.subadditive (S:=U) (μ:=volume) bnd.measure_lt_top x y
    have q := Continuum.ConvexSpectrum.subadditive (S:=U) (μ:=volume) bnd.measure_lt_top (x+y) (-y)
    rw [add_neg_cancel_right,loss_even op bnd y] at q
    have h := bA y
    have e := mul_le_mul_of_nonneg_right (show A ≤ M from by dsimp [M]; linarith) (norm_nonneg y)
    exact ⟨by linarith,by linarith⟩
  intro x
  rw [Continuum.SpectralBody.deficit_eq op.measurableSet bnd.measure_lt_top]
  by_cases hx : ‖x‖ ≤ 1
  · exact (bK x hx).trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (sq_nonneg _))
  · have h := bA x
    have w := width_bound C op bnd x
    have z : ‖x‖ ≤ ‖x‖^2 := by nlinarith [le_of_not_ge hx]
    calc
      _ ≤ |loss volume U x|+|width (halfArea C) x| := abs_sub _ _
      _ ≤ A*‖x‖+‖x‖*W :=
        add_le_add (by rw [abs_of_nonneg (show 0 ≤ loss volume U x from measureReal_nonneg)]; exact h) w
      _ = (A+W)*‖x‖ := by ring
      _ ≤ M*‖x‖^2 := mul_le_mul (by dsimp [M]; linarith) z (norm_nonneg _) (by dsimp [M]; positivity)

/-- One area measure works for interior losses and the spectral cosine
model for every regular-open bounded flat-boundary region. -/
theorem exists_area_model (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (regular : interior (closure U) = U) (flat : FlatBoundary U) :
    ∃ (C : Cover U) (M : ℝ), IsFiniteMeasure (area C) ∧ IsFiniteMeasure (halfArea C) ∧
      Models (angular U) (halfArea C) M := by
  obtain ⟨C⟩ := exists_cover flat
  obtain ⟨M,h⟩ := spectral_models C op bnd regular
  exact ⟨C,M,area_finite C op bnd,halfArea_finite C op bnd,h⟩

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.spectral_models
#print axioms Lattice.CrossPoly.exists_area_model
