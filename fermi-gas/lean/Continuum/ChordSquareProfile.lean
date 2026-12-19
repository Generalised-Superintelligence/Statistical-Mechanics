module

public import Continuum.ChordSquareGeometry
public import Continuum.IntervalOscillation

/-!
# The profile in difference coordinates

The logarithmic ratio splits into two chord terms. After a dilation of
the inner coordinate, reflection about its midpoint gives the profile
used in the radius average.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
open Continuum.OffBandLog (ell band)
open Continuum.ChordPhase (phase chord sectionValue profile)

namespace Continuum.ChordSquare

theorem phase_neg (v x : ℝ) : phase v (-x) = -phase v x := by
  simp [phase,neg_div,mul_neg,Real.sin_neg]
  ring

/-- Evaluating the two logarithms after writing q=d*t-1. -/
theorem phase_argument {d t : ℝ} (hd : 0 < d)
    (ht : 0 < t) (hk : t < 2/d-1) :
    ell (d+(d*t-1)) - ell (d*t-1) =
      chord t + chord (2/d-1-t) := by
  let p := d + (d*t-1)
  let q := d*t-1
  let k := 2/d-1-t
  have hkp : 0 < k := by dsimp [k]; linarith
  have hp : p ∈ band := by
    change -1 < p ∧ p < 1
    have h := mul_lt_mul_of_pos_left hk hd
    rw [show d * (2/d-1) = 2-d by field_simp] at h
    dsimp [p]
    constructor
    · nlinarith only [mul_pos hd ht,hd]
    · linarith
  have hq : q ∈ band := by
    change -1 < q ∧ q < 1
    have h : d + (d*t-1) < 1 := hp.2
    dsimp [q]
    exact ⟨by nlinarith only [mul_pos hd ht],by linarith⟩
  have a : 0 < 1+p := by linarith [hp.1]
  have b : 0 < 1-p := sub_pos.mpr hp.2
  have c : 0 < 1+q := by linarith [hq.1]
  have e : 0 < 1-q := sub_pos.mpr hq.2
  have hfirst : (1+p)/(1+q) = 1+1/t := by
    dsimp [p,q]
    field_simp [hd.ne',ht.ne']
    ring
  have hsecond : (1-q)/(1-p) = 1+1/k := by
    apply (div_eq_iff b.ne').mpr
    have hmul : d*k = 2-d-d*t := by dsimp [k]; field_simp
    have eK : d*k = 1-p := by dsimp [p]; linarith
    rw [← eK]
    calc
      1-q = d*k+d := by dsimp [q]; linarith [hmul]
      _ = (1+1/k)*(d*k) := by field_simp
  change ell p - ell q = chord t + chord k
  rw [chord,chord,← hfirst,← hsecond]
  unfold ell
  rw [Real.log_div a.ne' b.ne',Real.log_div c.ne' e.ne',
    Real.log_div a.ne' c.ne',Real.log_div e.ne' b.ne']
  ring

private theorem interval_integral_eq {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) :
    (∫ t in Ioo a b, f t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]

/-- Reflecting around the midpoint halves the integral of the sum of
the two chord phases. -/
theorem profile_midpoint (v : ℝ) {d : ℝ} (hd : 0 < d) (h₂ : d < 2) :
    profile v d = ∫ t in Ioo 0 (2/d-1),
      phase v (chord t + chord (2/d-1-t)) := by
  let k := 2/d-1
  let m := 1/d-1/2
  let g : ℝ → ℝ := fun t => phase v (chord t + chord (k-t))
  have hm : m = k/2 := by dsimp [m,k]; ring
  have hk : 0 < k := by
    dsimp [k]
    linarith [show 1 < 2/d from (lt_div_iff₀ hd).mpr (by linarith)]
  have hm₀ : 0 < m := by rw [hm]; positivity
  have hmk : m ≤ k := by rw [hm]; linarith
  have hmg : Measurable g := by unfold g phase chord; fun_prop
  have hInt (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable g volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    refine (integrableOn_const (C := ChordPhase.cost v) measure_Ioo_lt_top.ne).mono'
      hmg.aestronglyMeasurable ?_
    exact ae_of_all _ (fun t => by
      dsimp [g]
      exact ChordPhase.bounded _ _)
  have hsection : sectionValue v d = (Iic m).indicator g := by
    ext t
    rw [sectionValue,ite_eq_right hd.ne']
    change (if t ≤ m then g t else 0) = (Iic m).indicator g t
    by_cases h : t ≤ m
    · rw [indicator_of_mem h,ite_eq_left h]
    · rw [indicator_of_notMem h,ite_eq_right h]
  have hhalf : Ioi (0:ℝ) ∩ Iic m = Ioc 0 m := rfl
  rw [profile,hsection,setIntegral_indicator measurableSet_Iic,hhalf,
    integral_Ioc_eq_integral_Ioo,interval_integral_eq hm₀.le]
  change 2 * (∫ t in (0:ℝ)..m, g t) = ∫ t in Ioo 0 k, g t
  rw [interval_integral_eq hk.le,
    ← intervalIntegral.integral_add_adjacent_intervals (hInt 0 m hm₀.le) (hInt m k hmk)]
  have href := intervalIntegral.integral_comp_sub_left (f := g) (a := (0:ℝ)) (b := m) k
  have he : ∀ t, g (k-t) = g t := by
    intro t
    simp only [g,sub_sub_cancel]
    rw [add_comm]
  rw [show k-m = m by rw [hm]; ring,sub_zero] at href
  simp_rw [he] at href
  rw [← href,two_mul]

/-- The inner integral in the original triangle acquires exactly the
Jacobian factor d after the chord substitution. -/
theorem inner_phase_integral (v : ℝ) {d : ℝ} (hd : 0 < d) (h₂ : d < 2) :
    (∫ q in Ioo (-1) (1-d), phase v (ell (d+q)-ell q)) = d * profile v d := by
  let k := 2/d-1
  let g : ℝ → ℝ := fun q => phase v (ell (d+q)-ell q)
  have hk : 0 < k := by
    dsimp [k]
    linarith [show 1 < 2/d from (lt_div_iff₀ hd).mpr (by linarith)]
  have hx := intervalIntegral.smul_integral_comp_mul_add (f := g)
    (a := (0:ℝ)) (b := k) d (-1)
  rw [smul_eq_mul,mul_zero,zero_add,show d*k + (-1) = 1-d by
    dsimp [k]; field_simp; ring] at hx
  change (∫ q in Ioo (-1) (1-d), g q) = _
  rw [interval_integral_eq (show (-1:ℝ) ≤ 1-d by linarith),← hx,
    ← interval_integral_eq hk.le,profile_midpoint v hd h₂]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  change phase v (ell (d+(d*t + -1))-ell (d*t + -1)) =
    phase v (chord t + chord (2/d-1-t))
  rw [← sub_eq_add_neg,phase_argument hd ht.1 ht.2]

/-- The profile vanishes at and above the maximal separation. -/
theorem profile_zero (v : ℝ) {d : ℝ} (hd : 2 ≤ d) : profile v d = 0 := by
  have hp : 0 < d := by linarith
  have hc : 1/d - 1/2 ≤ 0 := by
    linarith [show 1/d ≤ 1/2 from (div_le_iff₀ hp).mpr (by linarith)]
  rw [profile]
  have he : (∫ t in Ioi (0:ℝ), sectionValue v d t) = 0 := by
    calc
      _ = ∫ _ in Ioi (0:ℝ), (0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have hb : ¬t ≤ 1/d-1/2 := not_le.mpr (hc.trans_lt ht)
        rw [sectionValue,ite_eq_right hp.ne',ite_eq_right hb]
      _ = 0 := by simp
  rw [he,mul_zero]

#print axioms phase_argument
#print axioms profile_midpoint
#print axioms inner_phase_integral
#print axioms profile_zero

end Continuum.ChordSquare
