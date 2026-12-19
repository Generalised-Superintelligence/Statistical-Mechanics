module

public import Lattice.ColdTransferCore

/-!
# Approximation in the weighted derivative norm

Clamping the derivative away from the two endpoints permits uniform
polynomial approximation. The stronger endpoint exponent makes the
clamping error small in the weaker weighted norm.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open Continuum
open Continuum.ResolventWeight (weight)
open Continuum.SpectrumCount (domain)
open scoped Classical
namespace Lattice.ColdTransfer

def clamp (δ t : ℝ) := max δ (min t (1-δ))

theorem clamp_range {δ : ℝ} (_hd : 0 < δ) (hδ : δ ≤ 1/2) (t : ℝ) :
    clamp δ t ∈ Icc δ (1-δ) := by
  refine ⟨le_max_left _ _,max_le ?_ (min_le_right _ _)⟩
  linarith

theorem clamp_interior {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/2) (t : ℝ) :
    clamp δ t ∈ Ioo (0:ℝ) 1 := by
  have h := clamp_range hd hδ t
  exact ⟨hd.trans_le h.1,h.2.trans_lt (by linarith)⟩

theorem clamp_variance {δ t : ℝ} (_hd : 0 < δ) (hδ : δ ≤ 1/2) (_ht : t ∈ Ioo (0:ℝ) 1) :
    t*(1-t) ≤ clamp δ t*(1-clamp δ t) := by
  by_cases hl : t < δ
  · have h : t ≤ 1-δ := by linarith
    rw [clamp,min_eq_left h,max_eq_left hl.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (show 0 ≤ 1-δ-t by linarith)]
  by_cases hr : 1-δ < t
  · rw [clamp,min_eq_right hr.le,max_eq_right (show δ ≤ 1-δ by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (show 0 ≤ t-δ by linarith)]
  rw [clamp,min_eq_left (le_of_not_gt hr),max_eq_right (le_of_not_gt hl)]

theorem clamp_equal {δ t : ℝ} (h₀ : δ ≤ t) (h₁ : t ≤ 1-δ) : clamp δ t = t := by
  rw [clamp,min_eq_left h₁,max_eq_right h₀]

theorem clamp_error {D : ℝ → ℝ} {δ u r C ε : ℝ}
    (hd : 0 < δ) (hδ : δ ≤ 1/2) (hu : u ≤ 1) (hr : r < u) (hC : 0 ≤ C)
    (hε : 0 < ε) (hs : (2*C)*δ^(u-r) ≤ ε)
    (hD : ∀ t ∈ Ioo (0:ℝ) 1, |D t| ≤ C * weight u t)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : |D t - D (clamp δ t)| ≤ ε * weight r t := by
  by_cases hm : δ ≤ t ∧ t ≤ 1-δ
  · rw [clamp_equal hm.1 hm.2,sub_self,abs_zero]
    exact mul_nonneg hε.le (ResolventWeight.positive ht _).le
  have hv : t*(1-t) ≤ δ := by
    rcases not_and_or.mp hm with h|h
    · exact (mul_le_of_le_one_right ht.1.le (sub_le_self _ ht.1.le)).trans (le_of_not_ge h)
    · exact (mul_le_of_le_one_left (sub_nonneg.mpr ht.2.le) ht.2.le).trans (by linarith [lt_of_not_ge h])
  have hw : weight u (clamp δ t) ≤ weight u t :=
    Real.rpow_le_rpow_of_nonpos (ResolventWeight.both ht) (clamp_variance hd hδ ht) (sub_nonpos.mpr hu)
  calc
    _ ≤ |D t| + |D (clamp δ t)| := abs_sub _ _
    _ ≤ C*weight u t + C*weight u t := add_le_add (hD t ht)
      ((hD _ (clamp_interior hd hδ t)).trans (mul_le_mul_of_nonneg_left hw hC))
    _ = (2*C)*weight u t := by ring
    _ = (2*C)*(t*(1-t))^(u-r)*weight r t := by rw [weight_ratio (u := u) (r := r) ht]; ring
    _ ≤ ε*weight r t := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ResolventWeight.both ht).le hv (sub_nonneg.mpr hr.le))
        (by positivity)).trans hs) (ResolventWeight.positive ht _).le

theorem weighted_approximation {D : ℝ → ℝ} {u r C ε : ℝ}
    (h : ContinuousOn D (Ioo (0:ℝ) 1)) (hr : r < u) (hu : u ≤ 1) (hC : 0 ≤ C) (hε : 0 < ε)
    (hD : ∀ t ∈ Ioo (0:ℝ) 1, |D t| ≤ C*weight u t) :
    ∃ R : Polynomial ℝ, ∀ t ∈ Ioo (0:ℝ) 1, |D t - R.eval t| ≤ ε*weight r t := by
  obtain ⟨δ₀,h₀,hsmall⟩ := WeightedPolynomial.small hr (half_pos hε) (2*C)
  let δ := min δ₀ (1/2)
  have hd : 0 < δ := lt_min h₀ (by norm_num)
  have hδ : δ ≤ 1/2 := min_le_right _ _
  have hs : (2*C)*δ^(u-r) ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le (min_le_left _ _) (sub_nonneg.mpr hr.le))
      (by positivity)).trans hsmall
  have hc : Continuous (clamp δ) := by unfold clamp; fun_prop
  have hc' : ContinuousOn (fun t => D (clamp δ t)) (Icc (0:ℝ) 1) :=
    h.comp hc.continuousOn (fun t _ => clamp_interior hd hδ t)
  obtain ⟨R,hR⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hc' _ (half_pos hε)
  refine ⟨R,fun t ht => ?_⟩
  refine (abs_sub_le _ (D (clamp δ t)) _).trans ?_
  have hp : |D (clamp δ t) - R.eval t| ≤ ε/2 * weight r t := by
    rw [abs_sub_comm]
    exact (hR t (Ioo_subset_Icc_self ht)).le.trans
      (le_mul_of_one_le_right (half_pos hε).le (weight_ge_one (hr.le.trans hu) ht))
  exact (add_le_add (clamp_error hd hδ hu hr hC (half_pos hε) hs hD t ht) hp).trans_eq (by ring)

theorem unit_tails {q : ℝ} (hq : 0 < q) : EndpointShift.Tails domain (fun _ => (1:ℂ)) q 1 := by
  refine ⟨ae_restrict_mem measurableSet_Ioo,measurable_const,integrable_const _,?_,?_⟩
  · intro r hr
    simp only [norm_one,one_mul]
    rw [LogShift.cut _ le_rfl hr.1.le hr.2,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul,mul_one]
    exact Real.self_le_rpow_of_le_one hr.1.le hr.2 (by linarith)
  · intro r hr
    simp only [norm_one,one_mul]
    rw [LogShift.cut _ (sub_nonneg.mpr hr.2) (sub_le_self _ hr.1.le) le_rfl,intervalIntegral.integral_const]
    simp only [sub_sub_cancel,smul_eq_mul,mul_one]
    exact Real.self_le_rpow_of_le_one hr.1.le hr.2 (by linarith)

theorem weight_integrable {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : Integrable (weight r) domain := by
  have h := (EndpointShift.weighted (unit_tails (half_pos hr.1)) hr).weighted
  simpa only [norm_one,mul_one] using h

theorem weight_integral_nonneg (r : ℝ) : 0 ≤ ∫ t, weight r t ∂domain :=
  integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s:=Ioo (0:ℝ) 1)] with t ht
    exact (ResolventWeight.positive ht r).le)

end Lattice.ColdTransfer
