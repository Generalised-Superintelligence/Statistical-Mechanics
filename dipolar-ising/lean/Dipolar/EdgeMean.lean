module

public import Dipolar.EdgeConstants

/-!
# Integrated coefficients of the right-hand edge

A lower polynomial gives a rational estimate on the zero mode. On
the other modes the geometric ratio is small enough to use a constant
lower bound. All estimates are for the physical pulse measure.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.PhysicalMix Dipolar.ZeroMode Dipolar.EdgeConstants

namespace Dipolar.EdgeMean

def weighted (f : ℝ → ℝ) (p : Space) := amplitude false p * f (ratio false p)
def mean (f : ℝ → ℝ) := ∫ p, weighted f p ∂law false
def remainder (r : ℝ) := r^2 - r^3

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem mass : Integrable (amplitude false) (law false) ∧
    (∫ p, amplitude false p ∂law false) = Periodization.kernel false 1 := by
  constructor
  · simpa using PhysicalMix.term_integrable false 0
  · simpa using (representation false 0).symm

theorem bounded (m : Measurable f) (u : ∀ r, 0 < r → r < 1 → 0 ≤ f r ∧ f r ≤ b) :
    Integrable (weighted f) (law false) := by
  have v := (amplitude_measurable false).mul (m.comp (ratio_measurable false))
  apply (mass.1.mul_const b).mono' v.aestronglyMeasurable
  filter_upwards [valid false] with p h
  obtain ⟨l,k⟩ := u _ h.2.1 h.2.2
  change ‖amplitude false p * f (ratio false p)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg h.1.le l)]
  exact mul_le_mul_of_nonneg_left k h.1.le

theorem slope_int : Integrable (weighted edgeSlope) (law false) := by
  apply bounded (b := 2) (by unfold edgeSlope; fun_prop)
  intro r p u
  have h := sub_pos.mpr u
  refine ⟨by unfold edgeSlope; positivity,?_⟩
  rw [edgeSlope,div_le_iff₀ (by positivity)]
  linarith only [p,one_le_mul_of_one_le_of_one_le (show 1 ≤ 1+r by linarith)
    (show 1 ≤ 1+r^2 by nlinarith)]

theorem curve_int : Integrable (weighted curve) (law false) := by
  apply bounded (b := 8) (by unfold curve denom; fun_prop)
  intro r p u
  have h := sub_pos.mpr u
  refine ⟨div_nonneg (by positivity) (positive p.le).le,?_⟩
  rw [curve,div_le_iff₀ (positive p.le)]
  nlinarith only [at_least p.le,u,sq_nonneg r]

theorem combo_int : Integrable (weighted combo) (law false) := by
  have e : weighted combo = fun p => weighted edgeSlope p - 3/2 * weighted curve p := by
    funext p; unfold weighted combo; ring
  rw [e]
  exact slope_int.sub (curve_int.const_mul _)

theorem rem_int : Integrable (weighted remainder) (law false) := by
  apply bounded (b := 1) (by unfold remainder; fun_prop)
  intro r p u
  unfold remainder
  have a := pow_le_pow_of_le_one p.le u.le (by decide : 2 ≤ 3)
  constructor <;> linarith only [a,pow_le_one₀ p.le u.le (n := 2),pow_nonneg p.le 3]

theorem lower (i : Integrable (weighted f) (law false)) (v : HasMoment g a)
    (l : ∀ r, 0 < r → r < 1 → g r ≤ f r)
    (k : ∀ r, 0 < r → r ≤ 1/400 → b ≤ f r) :
    a + (Periodization.kernel false 1 - 2) * b ≤ mean f := by
  have m : (∫ p in central, amplitude false p ∂law false) = 2 := by simpa using (power 0).2
  have t := integral_add_compl measurable mass.1
  rw [m,mass.2] at t
  have e : Periodization.kernel false 1 - 2 =
      ∫ p in centralᶜ, amplitude false p ∂law false := by linarith
  rw [mean,← integral_add_compl measurable i,← v.2,e,← integral_mul_const]
  apply add_le_add
  · refine integral_mono_ae v.1 i.integrableOn ?_
    filter_upwards [ae_restrict_of_ae (s := central) (valid false)] with p hp
    exact mul_le_mul_of_nonneg_left (l _ hp.2.1 hp.2.2) hp.1.le
  · refine integral_mono_ae (mass.1.mul_const b).integrableOn i.integrableOn ?_
    filter_upwards [ae_restrict_of_ae (s := centralᶜ) (valid false),
      ae_restrict_of_ae off_center,ae_restrict_mem measurable.compl] with p hp r c
    exact mul_le_mul_of_nonneg_left (k _ hp.2.1 (r c)) hp.1.le

theorem curvature : 133/100 < mean curve := by
  obtain ⟨a,ha,v⟩ := first_moment
  have r (z : ℝ) (p : 0 < z) (u : z ≤ 1/400) : 0 ≤ curve z := by
    have t : 0 < 1-z := by linarith
    exact div_nonneg (by positivity) (positive p.le).le
  linarith only [ha,lower curve_int v (fun _ p u => first_le p.le u.le) r]

theorem combination : 46/100 < mean edgeSlope - 3/2 * mean curve := by
  obtain ⟨a,ha,v⟩ := second_moment
  have q := lower combo_int v (fun _ p u => second_le p.le u.le)
    (fun _ p u => combo_outer p.le u)
  have e : mean combo = mean edgeSlope - 3/2 * mean curve := by
    have h : weighted combo = fun p => weighted edgeSlope p - 3/2 * weighted curve p := by
      funext p; unfold weighted combo; ring
    rw [mean,h,integral_sub slope_int (curve_int.const_mul _),integral_const_mul]
    rfl
  linarith only [ha,q,e,FirstKernel.min_ordinary]

theorem cubic : 9/100 < mean remainder := by
  have t := (power 2).add ((power 3).smul (-1))
  simp only [neg_one_mul,← sub_eq_add_neg] at t
  have e (r : ℝ) (p : 0 < r) (u : r ≤ 1/400) : 0 ≤ remainder r :=
    sub_nonneg.mpr (pow_le_pow_of_le_one p.le (by linarith) (by decide))
  have a := lower rem_int t (fun _ _ _ => le_rfl) e
  norm_num at a
  linarith only [a]

end Dipolar.EdgeMean
