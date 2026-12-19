module

public import Continuum.OffBandLog

/-!
# The off-band integral of two simple Cauchy factors
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Continuum.OffBandLog

def kernel (p q x : ℝ) := 1 / ((x-p)*(x-q))

def primitive (p q x : ℝ) :=
  (log (x-p)-log (x-q))/(p-q)

theorem primitive_deriv {p q : ℝ} (hp : p < 1) (hq : q < 1) (d : p ≠ q)
    (x : ℝ) (hx : x ∈ Ici (1:ℝ)) :
    HasDerivAt (primitive p q) (kernel p q x) x := by
  have a : 0 < x-p := sub_pos.mpr (hp.trans_le hx)
  have b : 0 < x-q := sub_pos.mpr (hq.trans_le hx)
  have h₁ := ((hasDerivAt_id' x).sub_const p).log a.ne'
  have h₂ := ((hasDerivAt_id' x).sub_const q).log b.ne'
  have j := (h₁.sub h₂).div_const (p-q)
  change HasDerivAt (primitive p q) ((1/(x-p) - 1/(x-q))/(p-q)) x at j
  have e : (1/(x-p)-1/(x-q))/(p-q) = kernel p q x := by
    unfold kernel
    field_simp [a.ne',b.ne',sub_ne_zero.mpr d]
    ring
  rw [e] at j
  exact j

theorem primitive_limit (p q : ℝ) :
    Tendsto (primitive p q) atTop (𝓝 0) := by
  have a : Tendsto (fun x : ℝ => x-q) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b+q)] with x hx
    linarith
  have b := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp a
  have c : Tendsto (fun x : ℝ => 1 + (q-p)*(x-q)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero,Function.comp_apply] using
      (b.const_mul (q-p)).const_add (1:ℝ)
  have l := (continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp c
  rw [log_one] at l
  have j := l.div_const (p-q)
  rw [zero_div] at j
  refine j.congr' ?_
  filter_upwards [eventually_ge_atTop (max p q+1)] with x hx
  have h₁ : 0 < x-p := by linarith [le_max_left p q]
  have h₂ : 0 < x-q := by linarith [le_max_right p q]
  change log (1+(q-p)*(x-q)⁻¹)/(p-q) = primitive p q x
  rw [primitive, ← log_div h₁.ne' h₂.ne']
  congr 2
  field_simp [h₂.ne']
  ring

theorem right_integrable {p q : ℝ} (hp : p < 1) (hq : q < 1) (d : p ≠ q) :
    IntegrableOn (kernel p q) (Ioi (1:ℝ)) := by
  apply integrableOn_Ioi_deriv_of_nonneg' (primitive_deriv hp hq d) _ (primitive_limit p q)
  intro x hx
  unfold kernel
  exact div_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr (hp.le.trans hx.le))
    (sub_nonneg.mpr (hq.le.trans hx.le)))

theorem right_integral {p q : ℝ} (hp : p < 1) (hq : q < 1) (d : p ≠ q) :
    (∫ x in Ioi (1:ℝ), kernel p q x) =
      (log (1-q)-log (1-p))/(p-q) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (primitive_deriv hp hq d)
    (right_integrable hp hq d) (primitive_limit p q),primitive]
  ring

theorem reflected (p q : ℝ) :
    (fun x => kernel p q (-x)) = kernel (-p) (-q) := by
  funext x
  unfold kernel
  congr 1
  ring

theorem neg_image : (fun x : ℝ => -x) '' Ioi 1 = Iio (-1) := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    show -y < -1
    exact neg_lt_neg h
  · intro h
    exact ⟨-x, by simpa using neg_lt_neg h, by simp⟩

theorem neg_deriv (x : ℝ) (_ : x ∈ Ioi (1:ℝ)) :
    HasDerivWithinAt (fun x : ℝ => -x) (-1) (Ioi 1) x :=
  ((hasDerivAt_id' x).neg).hasDerivWithinAt

theorem left_integrable {p q : ℝ} (hp : -1 < p) (hq : -1 < q) (d : p ≠ q) :
    IntegrableOn (kernel p q) (Iic (-1:ℝ)) := by
  have h := right_integrable (show -p < 1 by linarith) (show -q < 1 by linarith)
    (fun e => d (neg_inj.mp e))
  have g := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    neg_deriv (fun _ _ _ _ e => neg_inj.mp e) (kernel p q)
  rw [neg_image] at g
  simp only [abs_neg,abs_one,one_smul] at g
  rw [reflected] at g
  exact (integrableOn_congr_set_ae Iio_ae_eq_Iic).mp (g.mpr h)

theorem left_integral {p q : ℝ} (hp : -1 < p) (hq : -1 < q) (d : p ≠ q) :
    (∫ x in Iic (-1:ℝ), kernel p q x) =
      (log (1+p)-log (1+q))/(p-q) := by
  rw [← integral_comp_neg_Ioi (1:ℝ) (kernel p q),reflected]
  rw [right_integral (show -p<1 by linarith) (show -q<1 by linarith)
    (fun e => d (neg_inj.mp e))]
  rw [sub_neg_eq_add,sub_neg_eq_add]
  rw [show -p - -q = -(p-q) by ring,div_neg]
  ring

theorem exterior : bandᶜ = Iic (-1:ℝ) ∪ Ici 1 := by
  ext x
  simp only [band, mem_compl_iff,mem_Ioo,mem_union,mem_Iic,mem_Ici]
  rw [not_and_or,not_lt,not_lt]

theorem integrable_kernel {p q : ℝ} (hp : p ∈ band) (hq : q ∈ band) (d : p ≠ q) :
    IntegrableOn (fun x : ℝ => 1 / ((x-p)*(x-q))) bandᶜ := by
  change IntegrableOn (kernel p q) bandᶜ
  rw [exterior]
  exact (left_integrable hp.1 hq.1 d).union
    ((integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp (right_integrable hp.2 hq.2 d))

theorem integral_kernel {p q : ℝ} (hp : p ∈ band) (hq : q ∈ band) (d : p ≠ q) :
    (∫ x in bandᶜ, 1 / ((x-p)*(x-q))) = (ell p-ell q)/(p-q) := by
  change (∫ x in bandᶜ, kernel p q x) = _
  rw [exterior,setIntegral_union (Iic_disjoint_Ici.mpr (by norm_num))
    measurableSet_Ici (left_integrable hp.1 hq.1 d)
    ((integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp (right_integrable hp.2 hq.2 d)),
    integral_Ici_eq_integral_Ioi,left_integral hp.1 hq.1 d,right_integral hp.2 hq.2 d]
  rw [ell,ell, log_div (by linarith [hp.1]) (by linarith [hp.2]),
    log_div (by linarith [hq.1]) (by linarith [hq.2])]
  ring

end Continuum.OffBandLog
