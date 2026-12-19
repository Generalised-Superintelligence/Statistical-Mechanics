module

public import Dipolar.StripeMinimum

/-!
# Matching the Fourier contact point to the line crossings

The first ordinary crossing equals m/2. A polynomial lower bound
integrated on the zero mode gives a gap of at least 1/2 to the
second crossing. No numerical values of the crossings enter the proof.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.Moments Dipolar.LineRigidity Dipolar.EdgeSeries Dipolar.EdgeInterpolation
open Dipolar.PhysicalMix Dipolar.FourierSquare Dipolar.WidthKernel
open Dipolar.StripeEnergy (reference)
open Dipolar.LinePhase (band)

namespace Dipolar.FirstBand

def s (h : ℕ) := crossing (D false) h
def index (J : ℝ) := if J ≤ s 1 then 1 else (2:ℕ)

theorem first : s 1 = m/2 := by
  have i := (data false).integrable
  have e : s 1 = 2*D false 1-D false 2 := by norm_num [s,crossing]
  rw [e,m,EdgeMean.mean,D,widths,widths,← integral_const_mul,
    ← integral_sub ((i 1).const_mul _) (i 2),← integral_div]
  apply integral_congr_ae
  filter_upwards [valid false] with p hp
  have a := hp.2.1
  have h := sub_pos.mpr hp.2.2
  unfold weight profile EdgeMean.weighted EdgeConstants.edgeSlope
  rw [pow_one]
  field_simp
  ring

theorem test_int : Integrable (EdgeMean.weighted (fun r => 4*r*(1-r)^3)) (law false) := by
  apply EdgeMean.bounded (b := 4) (by fun_prop)
  intro r p u
  have h := sub_pos.mpr u
  refine ⟨by positivity,?_⟩
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ h.le (by linarith) (n := 3))).trans (by linarith)

theorem test_moment : 1/2 ≤ EdgeMean.mean (fun r => 4*r*(1-r)^3) := by
  have v := ((((ZeroMode.power 1).smul 4).add ((ZeroMode.power 2).smul (-12))).add
    ((ZeroMode.power 3).smul 12)).add ((ZeroMode.power 4).smul (-4))
  have a := EdgeMean.lower (b := 0) test_int v (fun _ _ _ => le_of_eq (by ring)) (by
    intro r p b
    have t : 0 < 1-r := by linarith
    positivity)
  norm_num at a
  linarith only [a]

theorem gap : 1/2 ≤ s 2 - s 1 := by
  have e : s 2 - s 1 = 4 * D false 2 - 2 * D false 3 - 2 * D false 1 := by
    norm_num [s,crossing]
    ring
  have i := (data false).integrable
  refine test_moment.trans ?_
  rw [e,EdgeMean.mean,D,widths,widths,widths,← integral_const_mul,← integral_const_mul,← integral_const_mul]
  have l : Integrable (fun p => 4 * (weight false p * profile (ratio false p) 2) -
      2 * (weight false p * profile (ratio false p) 3)) (law false) :=
    ((i 2).const_mul _).sub ((i 3).const_mul _)
  rw [← integral_sub ((i 2).const_mul _) ((i 3).const_mul _),← integral_sub l ((i 1).const_mul _)]
  refine integral_mono_ae test_int (l.sub ((i 1).const_mul _)) ?_
  filter_upwards [valid false] with p hp
  obtain ⟨ap,r,u⟩ := hp
  have h := sub_pos.mpr u
  let x := ratio false p
  have k (n : ℕ) (pn : 1 ≤ n) : (1-x)*(1+x^n) ≤ 1 := by
    have a : x^n ≤ x := by simpa only [pow_one] using pow_le_pow_of_le_one r.le u.le pn
    have t := mul_nonneg r.le (pow_nonneg r.le n)
    change 0 ≤ x*x^n at t
    linarith only [a,t]
  have g : (1-x)^2 * ((1+x^2)*(1+x^3)) ≤ 1 := by
    rw [sq,mul_mul_mul_comm]
    have t : 0 < 1-x := h
    have v : 0 < x := r
    exact (mul_le_mul (k 2 (by decide)) (k 3 (by decide)) (by positivity)
      zero_le_one).trans (by norm_num)
  refine le_trans (b := 4*(amplitude false p*ratio false p)*(1-ratio false p) /
    ((1+ratio false p^2)*(1+ratio false p^3))) ?_ (le_of_eq ?_)
  · rw [le_div_iff₀ (by positivity)]
    unfold EdgeMean.weighted
    unfold x at g
    linarith only [mul_le_mul_of_nonneg_left g
      (show 0 ≤ 4*amplitude false p*ratio false p*(1-ratio false p) by positivity)]
  · unfold weight profile
    rw [pow_one]
    field_simp
    ring

theorem above : threshold < s 1 := first.symm ▸ FirstSquare.above

theorem base_identity : EdgeInterpolation.base = dipole 0 0 - 2 * D false 1 := by
  obtain ⟨_,h⟩ := restriction false π 0
  simp only [angle,Bool.false_eq_true,ite_false,cos_pi,cos_zero] at h
  rw [EdgeInterpolation.base,eq_sub_iff_add_eq']
  have e : dipole π 0 - dipole 0 0 = (-2)*D false 1 := by
    rw [h,D,widths,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [valid false] with p hp
    have a := hp.2.1
    have u := sub_pos.mpr hp.2.2
    have x := denominator a hp.2.2 (le_refl 1)
    have y := denominator a hp.2.2 (by norm_num : (-1:ℝ) ≤ 1)
    unfold line weight profile
    rw [pow_one]
    generalize hx : 1-2*ratio false p*1+ratio false p^2 = X at x ⊢
    generalize hy : 1-2*ratio false p*(-1)+ratio false p^2 = Y at y ⊢
    field_simp
    rw [← hx,← hy]
    ring
  linarith only [e]

theorem one (J : ℝ) : reference J 1 = EdgeInterpolation.base := by
  have d : dipole 0 0 = (∑' a, PlaneKernel.interaction a)/2 := by
    simp [dipole,FourierSquare.mode]
  rw [base_identity,d,reference,StripeEnergy.constant,StripeLaw.value,widthEnergy]
  push_cast
  ring

theorem two (J : ℝ) : reference J 2 = EdgeInterpolation.base - (J - s 1) := by
  rw [← one J,reference,reference,StripeEnergy.constant,StripeLaw.value,StripeLaw.value,
    widthEnergy,widthEnergy,s,crossing]
  norm_num
  ring

theorem lower_band {J : ℝ} (h : J ≤ s 1) : band false J 1 :=
  ⟨by decide,Or.inl rfl,h⟩

theorem upper_band {J : ℝ} (a : s 1 ≤ J) (b : J ≤ s 1 + 34/100) : band false J 2 :=
  ⟨by decide,Or.inr a,show J ≤ s 2 by linarith only [gap,b]⟩

theorem choice {J : ℝ} (b : J ≤ s 1 + 34/100) : band false J (index J) := by
  rw [index]
  split
  · exact lower_band ‹_›
  · exact upper_band (le_of_not_ge ‹_›) b

theorem minimum (J : ℝ) : reference J (index J) =
    EdgeInterpolation.base - max 0 (J - s 1) := by
  rw [index]
  split
  · rw [one,max_eq_left (by linarith : J-s 1 ≤ 0),sub_zero]
  · rw [two,max_eq_right (by linarith : 0 ≤ J-s 1)]

end Dipolar.FirstBand
