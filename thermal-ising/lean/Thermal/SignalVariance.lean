module

public import Thermal.SignalTails

/-!
# A sharp bound on fluctuations of the block signal

The endpoints are the pressure derivatives divided by β. Instead of
assuming a decomposition into pure states, bound the error in the
variance inequality by the mean distance from the derivative interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Thermal.SquareSignal Thermal.Pure Thermal.StationaryResponse
open Thermal.LocalSignal Thermal.TiltedDensity Thermal.PressureInterval

namespace Thermal.SignalVariance

def variance (μ : Law Plane) (m : ℝ) (n : ℕ) :=
  ∫ x, (read n x - m)^2 ∂(μ : Measure State)

def spread (β J m : ℝ) := (m - left β J) * (right β J - m)

variable {β J m : ℝ} {μ : Law Plane} {n : ℕ}

theorem response_bound (h : At β J μ) : |response μ| ≤ 2 := by
  rw [← LocalSignal.mean (n := 1) (by decide) h.2,← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const
      (μ := (μ : Measure State)) (f := read 1) (C := (2:ℝ))
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact two (by decide) x)

theorem range (temp : 0 < β) (J : ℝ) : |left β J| ≤ 2 ∧ |right β J| ≤ 2 := by
  obtain ⟨μ,h,p⟩ := lower temp J
  obtain ⟨ν,r,q⟩ := upper temp J
  rw [← p,← q]
  exact ⟨response_bound h,response_bound r⟩

theorem scalar {x l r : ℝ} (u : |l| ≤ 2) (v : |r| ≤ 2) (w : |x| ≤ 2) :
    (x-l) * (x-r) ≤ 4 * SignalTails.distance l r x := by
  obtain ⟨a,b⟩ := abs_le.mp u
  obtain ⟨c,d⟩ := abs_le.mp v
  obtain ⟨e,f⟩ := abs_le.mp w
  unfold SignalTails.distance
  rcases le_total x l with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_right (show r-x ≤ 4 by linarith only [d,e])
      (sub_nonneg.mpr h), le_max_right (x-r) 0]
  rcases le_total r x with g | g
  · rw [max_eq_left (sub_nonneg.mpr g)]
    nlinarith only [mul_le_mul_of_nonneg_right (show x-l ≤ 4 by linarith only [a,f])
      (sub_nonneg.mpr g), le_max_right (l-x) 0]
  exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr g)).trans
    (mul_nonneg (by norm_num) (add_nonneg (le_max_right ..) (le_max_right ..)))

theorem integrate (μ : Law Plane) (m : ℝ) (n : ℕ) {f : State → ℝ} (hf : Continuous f)
    (a b : ℝ) (h : ∀ x, (read n x - m)^2 ≤ f x + a * read n x + b) :
    variance μ m n ≤ (∫ x, f x ∂(μ : Measure State)) +
      a * (∫ x, read n x ∂(μ : Measure State)) + b := by
  have c : Continuous (fun x => (read n x - m)^2) :=
    ((LocalSignal.cont n).sub continuous_const).pow 2
  have z : Continuous (fun x => a * read n x) := continuous_const.mul (LocalSignal.cont n)
  have fi := hf.integrable_of_hasCompactSupport (μ := (μ : Measure State))
    (HasCompactSupport.of_compactSpace _)
  have zi := z.integrable_of_hasCompactSupport (μ := (μ : Measure State))
    (HasCompactSupport.of_compactSpace _)
  have q : Integrable (fun x => f x + a * read n x) (μ : Measure State) := fi.add zi
  have s := integral_mono (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((fi.add zi).add (integrable_const b)) h
  simp only [Pi.add_apply,integral_add q (integrable_const b),integral_add fi zi,
    integral_const_mul,integral_const,probReal_univ,one_smul] at s
  exact s

theorem finite (temp : 0 < β) (p : 0 < n) (law : At β J μ) (b : response μ = m) :
    variance μ m n ≤ spread β J m + 4 * (∫ x, SignalTails.distance (left β J) (right β J)
      (read n x) ∂(μ : Measure State)) := by
  let l := left β J
  let r := right β J
  have h (x : State) : (read n x - m)^2 ≤ 4 * SignalTails.distance l r (read n x)
      + (l+r-2*m) * read n x + (m^2-l*r) := by
    linarith only [scalar (range temp J).1 (range temp J).2 (two p x)]
  have c : Continuous (fun x => 4 * SignalTails.distance l r (read n x)) :=
    continuous_const.mul (SignalTails.continuous_distance l r n)
  have v := integrate μ m n c _ _ h
  rw [integral_const_mul,LocalSignal.mean p law.2,b] at v
  unfold spread
  unfold l r at v
  linarith only [v]

theorem eventual (temp : 0 < β) {ν : ℕ → Law Plane} (law : ∀ n, At β J (ν n))
    (b : ∀ n, response (ν n) = m) {c : ℝ} (h : spread β J m < c) :
    ∀ᶠ n in atTop, variance (ν n) m n < c := by
  have a := ((SignalTails.limit temp (fun n => (law n).1)).const_mul 4).const_add (spread β J m)
  rw [mul_zero,add_zero] at a
  filter_upwards [eventually_gt_atTop (0:ℕ),a.eventually (gt_mem_nhds h)] with n p q
  exact (finite temp p (law n) (b n)).trans_lt q

theorem lower_bound (p : 0 < n) (h : At β J μ) (m : ℝ) :
    (response μ - m)^2 ≤ variance μ m n := by
  have c : Continuous (fun x => (read n x - m)^2) :=
    ((LocalSignal.cont n).sub continuous_const).pow 2
  have w := integrate μ (response μ) n c (2 * (m - response μ)) ((response μ)^2 - m^2)
    (fun x => by apply le_of_eq; ring)
  rw [LocalSignal.mean p h.2] at w
  have a : 0 ≤ variance μ (response μ) n := integral_nonneg (fun _ => sq_nonneg _)
  unfold variance at *
  linarith only [w,a]

theorem attain (temp : 0 < β) (w : realizes β J m) :
    ∃ μ, At β J μ ∧ response μ = m ∧ ∀ n : ℕ, 0 < n → spread β J m ≤ variance μ m n := by
  obtain ⟨l,r⟩ := (exact_range temp _ _).mp w
  rcases l.eq_or_lt with e|e
  · obtain ⟨μ,q,b⟩ := w
    refine ⟨μ,q,b,fun n p => ?_⟩
    rw [spread,e,sub_self,zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _
  have d := sub_pos.mpr (e.trans_le r)
  let a := (right β J - m) / (right β J - left β J)
  have low : 0 ≤ a := div_nonneg (sub_nonneg.mpr r) d.le
  have high : a ≤ 1 := (div_le_one d).mpr (sub_le_sub_left l _)
  obtain ⟨μ,q,s⟩ := lower temp J
  obtain ⟨ν,t,u⟩ := upper temp J
  refine ⟨_,ResponseInterval.convex low high q t,?_,?_⟩
  · have c := ResponseInterval.mean low high μ ν (TiltedBudget.continuous_signal 0)
    change response _ = a * response μ + (1-a) * response ν at c
    rw [c,s,u]
    unfold a
    field_simp
    ring
  intro n p
  have c : Continuous (fun x => (read n x - m)^2) :=
    ((LocalSignal.cont n).sub continuous_const).pow 2
  rw [variance,ResponseInterval.mean low high μ ν c]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (lower_bound p q m) low)
    (mul_le_mul_of_nonneg_left (lower_bound p t m) (sub_nonneg.mpr high)))
  rw [s,u]
  unfold a spread
  apply le_of_eq
  field_simp
  ring

end Thermal.SignalVariance
