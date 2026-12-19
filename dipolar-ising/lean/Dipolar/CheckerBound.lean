module

public import Dipolar.LineGain

/-!
# A uniform bound throughout the checkerboard sequence

The lower bound keeps four nonnegative terms. The first two are the
deficits in the one-dimensional comparison. The third is a local
excess over the price of one optimal direction. The fourth controls
the density of squares whose four spins do not sum to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Function
open Dipolar.Stationary Dipolar.PlaneEnergy Dipolar.LineGain Dipolar.Corners
open Dipolar.AxialSum Dipolar.SpectralGap

namespace Dipolar.CheckerBound

def reference (J : ℝ) (h : ℕ) := bulk neel J - gain J h
def price (J : ℝ) (h : ℕ) (x : Config) :=
  localValue J false x + localValue J true x + gain J h * around x - (first J + value J h)
def defect (μ : Measure Config) (J : ℝ) (v : Bool) :=
  lineEnergy μ J v - ∫ x, localValue J v x ∂μ
def regular (v : Bool) (x : Config) :=
  LineLaw.frozen (shift (along v 1)) bit x ∨
    LineLaw.supported (shift (along v 1)) bit (fun _ => True) x

variable {μ : Measure Config} [IsProbabilityMeasure μ] {J B : ℝ} {h : ℕ}

theorem price_int (μ : Measure Config) [IsProbabilityMeasure μ] (J : ℝ) (h : ℕ) :
    Integrable (price J h) μ :=
  (((LineGain.integrable μ J false).add (LineGain.integrable μ J true)).add
    ((Corners.integrable continuous_around).const_mul _)).sub (integrable_const _)

theorem price_mean (inv : Invariant μ) (J : ℝ) (h : ℕ) :
    (∫ x, price J h x ∂μ) = (∫ x, localValue J false x ∂μ) +
      (∫ x, localValue J true x ∂μ) + gain J h * cost (pair μ) - (first J + value J h) := by
  have r : Integrable (fun x => localValue J false x + localValue J true x) μ :=
    (LineGain.integrable μ J false).add (LineGain.integrable μ J true)
  have t : Integrable (fun x => gain J h * around x) μ :=
    (Corners.integrable continuous_around).const_mul _
  have u : Integrable (fun x => localValue J false x + localValue J true x +
      gain J h * around x) μ := r.add t
  unfold price
  rw [integral_sub u (integrable_const _),integral_add r t,
    integral_add (LineGain.integrable μ J false) (LineGain.integrable μ J true),
    integral_const_mul,around_mean inv]
  simp

theorem price_nonneg (w : choice J h) (x : Config) : 0 ≤ price J h x :=
  sub_nonneg.mpr (local_bound w x)

theorem line_defect (inv : Invariant μ) (J : ℝ) (v : Bool) :
    0 ≤ defect μ J v ∧ (defect μ J v = 0 ↔ ∀ᵐ x ∂μ, regular v x) := by
  rw [defect,sub_nonneg,sub_eq_zero,eq_comm]
  exact SiteEnergy.line_lemma true J (inv (along v 1)) bit_meas

theorem field_lower (inv : Invariant μ) (B : ℝ) :
    B * magnetization μ ≤ |B| / 2 * cost (pair μ) := by
  have b := mul_le_mul_of_nonneg_left (Corners.field inv) (abs_nonneg B)
  have a := le_abs_self (B * magnetization μ)
  rw [abs_mul] at a
  linarith only [a,b]

theorem coercive (inv : Invariant μ) (J B : ℝ) (h : ℕ) :
    reference J h + defect μ J false + defect μ J true +
      (∫ x, price J h x ∂μ) + margin J B h * cost (pair μ) ≤ energy μ J B := by
  rw [physical inv,price_mean inv]
  unfold reference defect margin gain
  linarith only [PlaneEnergy.gap inv,field_lower inv B]

theorem lower (inv : Invariant μ) (w : choice J h) (B : ℝ) :
    reference J h + margin J B h * cost (pair μ) ≤ energy μ J B := by
  have n : 0 ≤ ∫ x, price J h x ∂μ := integral_nonneg (price_nonneg w)
  linarith only [coercive inv J B h,(line_defect inv J false).1,(line_defect inv J true).1,n]

theorem small_field (inv : Invariant μ) (w : choice J h) (low : J ≤ Moments.threshold)
    (field : |B| ≤ 101/11520) : reference J h ≤ energy μ J B := by
  have nn : 0 ≤ cost (pair μ) :=
    (mul_nonneg (by norm_num) (abs_nonneg _)).trans (Corners.field inv)
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (margin_pos low field h).le nn))
    (lower inv w B)

theorem equality (inv : Invariant μ) (w : choice J h) (pos : 0 < margin J B h)
    (eq : energy μ J B = reference J h) :
    (∀ᵐ x ∂μ, ∀ a, total (shift a x) = 0) ∧
    (∀ᵐ x ∂μ, regular false x) ∧ (∀ᵐ x ∂μ, regular true x) ∧
    (∀ᵐ x ∂μ, localValue J false x + localValue J true x = first J + value J h) := by
  have nn : 0 ≤ cost (pair μ) :=
    (mul_nonneg (by norm_num) (abs_nonneg _)).trans (Corners.field inv)
  have z : cost (pair μ) = 0 := by
    have u := lower inv w B
    exact le_antisymm (le_of_mul_le_mul_left (by linarith only [u,eq]) pos) nn
  have k := coercive inv J B h
  rw [eq,z,mul_zero] at k
  have n : 0 ≤ ∫ x, price J h x ∂μ := integral_nonneg (price_nonneg w)
  obtain ⟨a,b⟩ := line_defect inv J false
  obtain ⟨c,d⟩ := line_defect inv J true
  refine ⟨Corners.zero inv z,b.mp (by linarith only [k,n,a,c]),d.mp (by linarith only [k,n,a,c]),?_⟩
  have p := (integral_eq_zero_iff_of_nonneg (price_nonneg w) (price_int μ J h)).mp
    (by linarith only [k,n,a,c])
  have u := (integral_eq_zero_iff_of_nonneg around_nn (Corners.integrable continuous_around)).mp
    ((around_mean inv).trans z)
  filter_upwards [p,u] with x hx ux
  change price J h x = 0 at hx
  change around x = 0 at ux
  rwa [price,ux,mul_zero,add_zero,sub_eq_zero] at hx

end Dipolar.CheckerBound
