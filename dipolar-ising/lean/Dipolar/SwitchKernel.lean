module

public import Dipolar.SwitchMean
public import Dipolar.SiteEnergy

/-!
# An explicit cost for changing the run length

The factor from the two-wall inequality cancels the two powers of
1-q in the spin generating function. After mixing, the remaining
coefficient is a first difference of physical line interactions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.WallShift Dipolar.WallSwitch Dipolar.SwitchMean Dipolar.SpinEnergy
open Dipolar.LineSeries Dipolar.WidthKernel Dipolar.PhysicalLine
open Dipolar.PhysicalMix Dipolar.Moments Dipolar.Periodization

namespace Dipolar.SwitchKernel

def charge (alt : Bool) (H : ℕ) :=
  (kernel alt (2*H+1) - kernel alt (2*H+1+1))/16

def rate (alt : Bool) (H : ℕ) (p : Space) :=
  amplitude alt p * (ratio alt p)^(2*H) - amplitude alt p * (ratio alt p)^(2*H+1)

theorem integrable (alt : Bool) (H : ℕ) : Integrable (rate alt H) (law alt) :=
  (term_integrable alt (2*H)).sub (term_integrable alt (2*H+1))

theorem integral_rate (alt : Bool) (H : ℕ) : (∫ p, rate alt H p ∂law alt) = 16 * charge alt H := by
  unfold charge rate
  rw [integral_sub (term_integrable alt _) (term_integrable alt _),← representation,← representation]
  push_cast
  ring

theorem positive (alt : Bool) (H : ℕ) : 0 < charge alt H := by
  have e : ∀ᵐ p ∂law alt, 0 < rate alt H p := by
    filter_upwards [valid alt] with p hp
    rw [rate,pow_succ,← mul_assoc,← mul_one_sub]
    exact mul_pos (mul_pos hp.1 (pow_pos hp.2.1 _)) (sub_pos.mpr hp.2.2)
  have m := e.mono fun _ h => h.le
  have t : 0 < ∫ p, rate alt H p ∂law alt := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae m) ?_
    intro f
    obtain ⟨_,a,b⟩ := (e.and ((integral_eq_zero_iff_of_nonneg_ae m (integrable alt H)).mp f.symm)).exists
    exact a.ne' b
  linarith only [integral_rate alt H,t]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω ≃ᵐ Ω} {s : Ω → Bool} {q : ℝ}

theorem formula (t : MeasurePreserving T μ μ) (a : Measurable s) (p : 0 < q) (w : q < 1) :
    let h := returnTime T (wall T s)
    generating (correlation T s μ) q -
      (-2/(1-q)^2 * ∫ y in wall T s, profile q (h y) ∂μ) =
      4/(1-q)^2 * ∫ y in wall T s, 1/(1+q^h y) - z T s q y ∂μ := by
  intro h
  let ν := μ.restrict (wall T s)
  have hw : MeasurableSet (wall T s) := LineOptimum.wall_meas _ a
  have ma : Integrable (fun y => 1/(1+q^h y)) ν :=
    reference_int (measurable_returnTime t.measurable hw) p
  have mb : Integrable (z T s q) ν := z_int t.measurable a p w
  have e (y) : profile q (h y) = 2 * (1/(1+q^h y)) - 1 := by
    unfold profile
    field_simp
    ring
  have g : generating (correlation T s μ) q =
      -2/(1-q)^2 * ∫ x, 2 * z T s q x - 1 ∂ν := by
    apply mul_left_cancel₀ p.ne'
    rw [← generating_identity t.measurable a p w]
    unfold centered
    rw [wall_identity t T.measurableEmbedding a p w,← mul_assoc,
      show q * (-2/(1-q)^2) = -2*q/(1-q)^2 by ring]
    rfl
  simp_rw [e]
  rw [g,integral_sub (mb.const_mul 2) (integrable_const 1),
    integral_sub (ma.const_mul 2) (integrable_const 1),integral_sub ma mb,
    integral_const_mul,integral_const_mul]
  change -2/(1-q)^2 * (2 * _ - ∫ _, (1:ℝ) ∂ν) -
    -2/(1-q)^2 * (2 * _ - ∫ _, (1:ℝ) ∂ν) = _
  ring

theorem geometric (t : MeasurePreserving T μ μ) (a : Measurable s)
    (p : 0 < q) (w : q < 1) (H : ℕ) :
    let h := returnTime T (wall T s)
    μ.real (event T (wall T s) H) * (q^(2*H) * (1-q)) ≤ 16 *
      (generating (correlation T s μ) q - (-2/(1-q)^2 * ∫ y in wall T s, profile q (h y) ∂μ)) := by
  intro h
  rw [formula t a p w]
  have m := cost_bound t T.measurableEmbedding a p w H
  have u := sub_pos.mpr w
  dsimp only at m
  rw [← mul_assoc (16:ℝ),← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [m]

theorem pointwise (alt : Bool) (t : MeasurePreserving T μ μ) (a : Measurable s) (H : ℕ) :
    let ν := μ.restrict (wall T s)
    let h := returnTime T (wall T s)
    ∀ᵐ p ∂law alt, μ.real (event T (wall T s) H) * rate alt H p ≤
      16 * (measured alt (correlation T s μ) p - reference alt ν h p) := by
  intro ν h
  filter_upwards [valid alt] with p g
  have u := geometric t a g.2.1 g.2.2 H
  have e : reference alt ν h p = amplitude alt p *
      (-2 / (1-ratio alt p)^2 * ∫ y in wall T s, profile (ratio alt p) (h y) ∂μ) := by
    unfold reference contribution weight ν
    rw [integral_const_mul]
    ring
  rw [e,measured,rate,pow_succ]
  unfold h
  dsimp only at u
  linarith only [mul_le_mul_of_nonneg_left u g.1.le]

theorem physical (alt : Bool) (t : MeasurePreserving T μ μ) (a : Measurable s) (H : ℕ) :
    μ.real (event T (wall T s) H) * charge alt H ≤ pairEnergy alt T s μ -
      (-2 * ∫ y in wall T s, D alt (returnTime T (wall T s) y) ∂μ) := by
  let h := returnTime T (wall T s)
  let ν := μ.restrict (wall T s)
  have hw : MeasurableSet (wall T s) := LineOptimum.wall_meas _ a
  have mh : Measurable h := measurable_returnTime t.measurable hw
  have ih := (kac t hw).1
  have ir : Integrable (reference alt ν h) (law alt) :=
    (contribution_integrable alt mh ih).integral_prod_left.const_mul _
  have io := measured_integrable alt (correlation_bound T s μ)
  have ib : Integrable (fun p => measured alt (correlation T s μ) p - reference alt ν h p)
      (law alt) := io.sub ir
  have v := integral_mono_ae ((integrable alt H).const_mul _) (ib.const_mul 16)
    (pointwise alt t a H)
  rw [integral_const_mul,integral_const_mul,integral_sub io ir,integral_rate,
    reference_integral alt mh ih,measured_integral alt (correlation_bound T s μ)] at v
  unfold h at v
  unfold pairEnergy
  linarith only [v]

theorem line (alt : Bool) (J : ℝ) (t : MeasurePreserving T μ μ) (a : Measurable s) (H : ℕ) :
    charge alt H * μ.real (event T (wall T s) H) ≤
      LineOptimum.energy alt J T s μ - SiteEnergy.average alt J T s μ := by
  rw [LineOptimum.energy_eq alt J T a,SiteEnergy.site_average alt J t a]
  linarith only [physical alt t a H]

end Dipolar.SwitchKernel
