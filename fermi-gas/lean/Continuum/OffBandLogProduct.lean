module

public import Continuum.OffBandLog

/-!
# Integrable control of the logarithmic divided difference
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace Continuum.OffBandLog

def logDivided (a b : ℝ) := (log a-log b)/(a-b)

theorem log_square_root {a : ℝ} (h : 0 < a) : log a = 2 * log (sqrt a) := by
  calc
    log a = log ((sqrt a)^2) := by rw [sq_sqrt h.le]
    _ = 2 * log (sqrt a) := by rw [log_pow]; norm_num

theorem logDivided_ordered {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    0 ≤ logDivided a b ∧ logDivided a b ≤ 2 * (sqrt a)⁻¹ * (sqrt b)⁻¹ := by
  have ha : 0 < a := hb.trans hab
  let u := sqrt a
  let v := sqrt b
  have up : 0 < u := sqrt_pos.mpr ha
  have vp : 0 < v := sqrt_pos.mpr hb
  have uv : v < u := sqrt_lt_sqrt hb.le hab
  have k : log (u/v) ≤ u/v-1 := log_le_sub_one_of_pos (div_pos up vp)
  rw [log_div up.ne' vp.ne'] at k
  have ab : a-b = (u-v)*(u+v) := by
    have h₁ : u^2 = a := sq_sqrt ha.le
    have h₂ : v^2 = b := sq_sqrt hb.le
    rw [← h₁, ← h₂]
    ring
  unfold logDivided
  refine ⟨div_nonneg (sub_nonneg.mpr (log_le_log hb hab.le)) (sub_pos.mpr hab).le,?_⟩
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  rw [log_square_root ha,log_square_root hb]
  change 2*log u-2*log v ≤ (2*u⁻¹*v⁻¹)*(a-b)
  calc
    _ ≤ 2*(u/v-1) := by linarith
    _ = 2*(u-v)*u/(u*v) := by
      field_simp [up.ne',vp.ne']
    _ ≤ 2*(u-v)*(u+v)/(u*v) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg up.le vp.le)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right vp.le)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr uv.le))
    _ = (2*u⁻¹*v⁻¹)*(a-b) := by rw [ab]; ring

theorem logDivided_symm (a b : ℝ) : logDivided a b = logDivided b a := by
  unfold logDivided
  rw [show log b-log a = -(log a-log b) by ring,
    show b-a = -(a-b) by ring,neg_div_neg_eq]

theorem logDivided_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ logDivided a b ∧ logDivided a b ≤ 2 * (sqrt a)⁻¹ * (sqrt b)⁻¹ := by
  rcases lt_trichotomy b a with h|h|h
  · exact logDivided_ordered hb h
  · subst a
    simp only [logDivided,sub_self,zero_div,le_refl,true_and]
    positivity
  rw [logDivided_symm a b]
  obtain ⟨p,q⟩ := logDivided_ordered ha h
  exact ⟨p,q.trans_eq (by ring)⟩

def leftWeight (p : ℝ) := (sqrt (1+p))⁻¹
def rightWeight (p : ℝ) := (sqrt (1-p))⁻¹

theorem split {p q : ℝ} (hp : p ∈ band) (hq : q ∈ band) :
    divided p q = logDivided (1+p) (1+q) + logDivided (1-q) (1-p) := by
  unfold divided logDivided
  have a : 0 < 1+p := by linarith [hp.1]
  have b : 0 < 1-p := by linarith [hp.2]
  have c : 0 < 1+q := by linarith [hq.1]
  have d : 0 < 1-q := by linarith [hq.2]
  rw [ell,ell,log_div a.ne' b.ne',log_div c.ne' d.ne',
    show 1+p-(1+q)=p-q by ring,show 1-q-(1-p)=p-q by ring]
  ring

theorem domination {p q : ℝ} (hp : p ∈ band) (hq : q ∈ band) :
    0 ≤ divided p q ∧ divided p q ≤
      2*(leftWeight p * leftWeight q) + 2*(rightWeight p * rightWeight q) := by
  have a := logDivided_bound (show 0 < 1+p by linarith [hp.1])
    (show 0 < 1+q by linarith [hq.1])
  have b := logDivided_bound (show 0 < 1-q by linarith [hq.2])
    (show 0 < 1-p by linarith [hp.2])
  rw [split hp hq]
  refine ⟨add_nonneg a.1 b.1,(add_le_add a.2 b.2).trans_eq ?_⟩
  unfold leftWeight rightWeight
  ring

theorem root_integrable : IntegrableOn (fun x : ℝ => (sqrt x)⁻¹) (Ioo 0 2) := by
  refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<2)).mpr
    (by norm_num : (-1:ℝ) < -1/2)).congr_fun
    (fun x hx => ?_) measurableSet_Ioo
  change x ^ (-1/2:ℝ) = (sqrt x)⁻¹
  rw [show (-1/2:ℝ) = -(1/2) by ring,rpow_neg hx.1.le,← sqrt_eq_rpow]

theorem left_image : (fun x : ℝ => 1+x) '' band = Ioo 0 2 := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · intro h
    refine ⟨x-1,⟨by linarith [h.1],by linarith [h.2]⟩,by ring⟩

theorem right_image : (fun x : ℝ => 1-x) '' band = Ioo 0 2 := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · intro h
    refine ⟨1-x,⟨by linarith [h.2],by linarith [h.1]⟩,by ring⟩

theorem left_integrable_weight : IntegrableOn leftWeight band := by
  have jac (x : ℝ) (_ : x ∈ band) :
      HasDerivWithinAt (fun x : ℝ => 1+x) 1 band x :=
    ((hasDerivAt_id' x).const_add 1).hasDerivWithinAt
  have g := integrableOn_image_iff_integrableOn_abs_deriv_smul measurable_band
    jac (fun _ _ _ _ e => by linarith) (fun x : ℝ => (sqrt x)⁻¹)
  rw [left_image] at g
  change IntegrableOn (fun x : ℝ => (sqrt (1+x))⁻¹) band
  simpa only [abs_one,one_smul] using g.mp root_integrable

theorem right_integrable_weight : IntegrableOn rightWeight band := by
  have jac (x : ℝ) (_ : x ∈ band) :
      HasDerivWithinAt (fun x : ℝ => 1-x) (-1) band x :=
    ((hasDerivAt_id' x).const_sub 1).hasDerivWithinAt
  have g := integrableOn_image_iff_integrableOn_abs_deriv_smul measurable_band
    jac (fun _ _ _ _ e => by linarith) (fun x : ℝ => (sqrt x)⁻¹)
  rw [right_image] at g
  change IntegrableOn (fun x : ℝ => (sqrt (1-x))⁻¹) band
  simpa only [abs_neg,abs_one,one_smul] using g.mp root_integrable

theorem integrable_divided :
    Integrable (fun pq : ℝ × ℝ => (ell pq.1-ell pq.2)/(pq.1-pq.2))
      ((volume.restrict band).prod (volume.restrict band)) := by
  change Integrable (fun pq : ℝ × ℝ => divided pq.1 pq.2) _
  have a := (left_integrable_weight.mul_prod left_integrable_weight).const_mul (2:ℝ)
  have b := (right_integrable_weight.mul_prod right_integrable_weight).const_mul (2:ℝ)
  refine (a.add b).mono' measurable_divided.aestronglyMeasurable ?_
  have mem : ∀ᵐ pq ∂(volume.restrict band).prod (volume.restrict band),
      pq ∈ band ×ˢ band := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurable_band.prod measurable_band)).mpr
    filter_upwards [ae_restrict_mem measurable_band] with p hp
    filter_upwards [ae_restrict_mem measurable_band] with q hq
    exact ⟨hp,hq⟩
  filter_upwards [mem] with pq hp
  rw [Real.norm_eq_abs,abs_of_nonneg (domination hp.1 hp.2).1]
  exact (domination hp.1 hp.2).2

end Continuum.OffBandLog
