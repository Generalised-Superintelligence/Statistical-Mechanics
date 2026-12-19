module

public import Dipolar.WideIntegrals

/-!
# Bounds uniform in the width and the jump index

The short-jump coefficient consists of the half-line inverse square
and a bounded correction. A long jump uses its distance from 2h + 1.
Both formulas are applied before adding the noncentral modes.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.TailMoments (width)
open Dipolar.WideScale Dipolar.ScaledMoment Dipolar.WideProfile Dipolar.WidePowers
open Dipolar.HermiteWeights Dipolar.ZeroMode Dipolar.PhysicalMix Dipolar.EdgeMean
open Dipolar.WideIntegrals

namespace Dipolar.WideEnclosure

def C (h n : ℕ) := center (raw h n)
def loc (h n : ℕ) := (n:ℝ)/width h
def A (s : ℝ) := 2/s^2 - F s

variable {h n : ℕ}

theorem grid (w : 1 ≤ n) (l : n ≤ h) : 0 < loc h n ∧ loc h n < 1 := by
  have j : (0:ℝ) < n := by exact_mod_cast w
  have p := dim h
  refine ⟨div_pos j p,(div_lt_one p).mpr ?_⟩
  unfold width
  linarith only [show (n:ℝ) ≤ h by exact_mod_cast l]

theorem basic (h : ℕ) (w : 1 ≤ n) :
    Has (width h) (fun r => r^(n-1)) (2/(loc h n)^2) := by
  have t := power (n-1)
  rw [Nat.cast_sub w,Nat.cast_one,sub_add_cancel] at t
  unfold Has loc
  have y := dim h
  have z : (0:ℝ) < n := by exact_mod_cast w
  convert t using 1
  field_simp

theorem high_pos : (0:ℝ) < WideScale.high := by norm_num [WideScale.high]
theorem low_pos : (0:ℝ) < low := by norm_num [low]

theorem short_estimate (a : 20 ≤ h) (w : 1 ≤ n) (l : n ≤ h) :
    |width h ^ 2 * C h n - A (loc h n)| ≤ 13/10000 := by
  let m := width h
  let s := loc h n
  let f (r : ℝ) := r^(n-1)-raw h n r
  have t := dim h
  have y : 20 ≤ m := by
    unfold m width
    linarith only [show (20:ℝ) ≤ h by exact_mod_cast a]
  have k : 2 ≤ m := by linarith
  obtain ⟨p,q⟩ := grid w l
  have pf := basic h w
  have pi : IntegrableOn (weighted (fun r => r^(n-1))) central (law false) := pf.1
  have pj := (HermiteWeights.integrable h w).integrableOn (s:=central)
  have e : weighted f = weighted (fun r => r^(n-1)) - weighted (raw h n) := by
    ext r
    simp [weighted,f,mul_sub]
  have i : IntegrableOn (weighted f) central (law false) := by rw [e];exact pi.sub pj
  have g : m^2*center f = 2/s^2 - m^2*C h n := by
    rw [center,e]
    simp only [Pi.sub_apply,integral_sub pi pj]
    have u : center (fun r => r^(n-1)) = 2/s^2 / m^2 := pf.2
    change m^2 * (center (fun r => r^(n-1)) - C h n) = _
    rw [u,mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ t.ne')]
  have calc₁ := below k p.le q le_rfl (by norm_num : (0:ℝ) ≤ 1)
  have calc₂ := below k p.le q (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num)
  have d : 0 ≤ 1/m := by have : 0 < m := t;positivity
  have b : 1/m ≤ 1/20 := one_div_le_one_div_of_le (by norm_num) y
  have r₁ (r : ℝ) (u : 0 < r) (v : r < 1) : 0 ≤ P (base m r) :=
    nonneg_of_mul_nonneg_left (low_pos.le.trans (factor u v a).1)
      (zero_lt_one.trans_le (scale_ge _ u.le))
  have ok (r : ℝ) (u : 0 < r) : 0 ≤ f r := sub_nonneg.mpr (EdgeIntervals.crude w u h)
  have edge := squeeze t i calc₁ calc₂ (fun r u v => by
    have x := mul_le_mul_of_nonneg_right (mono t (le_refl (0:ℝ)) d s r) (r₁ r u v)
    have z := mul_le_mul_of_nonneg_right (factor u v a).2 (ok r u)
    have o : f r * scale h r = num m s (1/m) r := short_jump u w l
    rw [← o] at x
    linarith only [x,z]) (fun r u v => by
    have x := mul_le_mul_of_nonneg_right (mono t d b s r) (r₁ r u v)
    have z := mul_le_mul_of_nonneg_right (factor u v a).1 (ok r u)
    have o : f r * scale h r = num m s (1/m) r := short_jump u w l
    rw [← o] at x
    linarith only [x,z])
  obtain ⟨α,β⟩ := ProfileBounds.short p.le q
  have e₁ := le_of_mul_le_mul_left (α.trans edge.1) high_pos
  have e₂ := le_of_mul_le_mul_left (edge.2.trans β) low_pos
  change |m^2*C h n - (2/s^2-F s)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [g,e₁,e₂]

theorem long_estimate (a : 20 ≤ h) (w : 1 ≤ n) (l : n ≤ h) :
    |width h ^ 2 * C h (2*h+1-n) - B (loc h n)| ≤ loc h n/2500 := by
  let m := width h
  let s := loc h n
  let k := 2*h+1-n
  have t := dim h
  have y : 2 ≤ m := by
    unfold m width
    linarith only [show (20:ℝ) ≤ h by exact_mod_cast a]
  obtain ⟨p,q⟩ := grid w l
  have v := above y p.le q
  have u : 1 ≤ k := by unfold k;omega
  have i := (HermiteWeights.integrable h u).integrableOn (s:=central)
  have d (r : ℝ) (x : 0 < r) (_z : r < 1) :
      raw h k r * scale h r = last m s r := long_jump x w l
  have edge := squeeze t i v v (fun r x z => by
    rw [← d r x z]
    linarith only [mul_le_mul_of_nonneg_right (factor x z a).2
      (HermiteWeights.bounded h x z u).1]) (fun r x z => by
    rw [← d r x z]
    linarith only [mul_le_mul_of_nonneg_right (factor x z a).1
      (HermiteWeights.bounded h x z u).1])
  obtain ⟨α,β⟩ := ProfileBounds.long p.le q
  have e₁ := le_of_mul_le_mul_left (α.trans edge.1) high_pos
  have e₂ := le_of_mul_le_mul_left (edge.2.trans β) low_pos
  unfold C
  apply abs_le.mpr
  constructor <;> linarith only [e₁,e₂]

theorem satellite (h : ℕ) (w : 1 ≤ n) :
    0 ≤ H h n - C h n ∧ H h n - C h n ≤ 5 / (400:ℝ)^(n-1) := by
  have i := HermiteWeights.integrable h w
  have j := integral_add_compl ZeroMode.measurable i
  have e : H h n - C h n = ∫ p in centralᶜ, weighted (raw h n) p ∂law false := by
    rw [H,mean,← j]
    unfold C center
    ring
  rw [e]
  have mass0 : (∫ p in central, amplitude false p ∂law false) = 2 := by simpa using (power 0).2
  have total := integral_add_compl ZeroMode.measurable EdgeMean.mass.1
  rw [mass0,EdgeMean.mass.2] at total
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae (s := centralᶜ) (valid false)] with p hp
    exact mul_nonneg hp.1.le (HermiteWeights.bounded h hp.2.1 hp.2.2 w).1
  · let u := 1/(400:ℝ)^(n-1)
    have b : (∫ p in centralᶜ, amplitude false p ∂law false) ≤ 5 := by
      linarith only [total,Quadrature.crude]
    apply le_trans _ (show 5*u ≤ 5/(400:ℝ)^(n-1) by unfold u;ring_nf;exact le_rfl)
    apply le_trans _ (mul_le_mul_of_nonneg_right b (by unfold u;positivity : 0 ≤ u))
    rw [← integral_mul_const]
    refine integral_mono_ae i.integrableOn (EdgeMean.mass.1.integrableOn.mul_const u) ?_
    filter_upwards [ae_restrict_of_ae (s := centralᶜ) (valid false),
      ae_restrict_of_ae off_center,ae_restrict_mem ZeroMode.measurable.compl] with p hp r c
    apply mul_le_mul_of_nonneg_left _ hp.1.le
    apply le_trans (EdgeIntervals.crude w hp.2.1 h)
    have g := pow_le_pow_left₀ hp.2.1.le (r c) (n-1)
    simpa only [div_pow,one_pow,u] using g

end Dipolar.WideEnclosure
