module

public import Dipolar.TiltedHeat
public import Dipolar.GroundStates

/-!
# Simultaneous supporting lines for all widths

In the staggered kernel every additional lattice spacing contracts
the deficit by at least a factor of ten. This absorbs the quadratic
cost of a square test, uniformly over all supporting widths.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open Dipolar.WidthKernel Dipolar.Moments Dipolar.LinePhase Dipolar.LineGain
open Dipolar.GroundStates (c)

namespace Dipolar.SupportMargin

variable {h n : ℕ} {J : ℝ}

theorem point {q : ℝ} (v : 0 < q) (a : q ≤ 1/20) (n : ℕ) :
    1 - profile q (n+1) ≤ (1-profile q n)/10 := by
  have b : q^n ≤ 1 := pow_le_one₀ v.le (by linarith only [a])
  have u : 10*(1+q^n)*q ≤ 1 + q^n*q := by
    linarith only [a,mul_le_mul_of_nonneg_right b v.le,show 0 ≤ q^n*q by positivity]
  rw [profile,profile,pow_succ]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ q^n by positivity)]

theorem contraction (n : ℕ) : threshold - D true (n+1) ≤ (threshold - D true n)/10 := by
  unfold D widths
  rw [StaggerBound.threshold_eq,
    ← integral_sub StaggerBound.integrable ((data true).integrable (n+1)),
    ← integral_sub StaggerBound.integrable ((data true).integrable n),← integral_div]
  refine integral_mono_ae (StaggerBound.integrable.sub ((data true).integrable (n+1)))
    ((StaggerBound.integrable.sub ((data true).integrable n)).div_const _) ?_
  filter_upwards [weighted_valid true,KernelBounds.half_gap] with p hp e
  have d := point hp.2.1 (e.trans StaggerBound.exp_bound) n
  linarith only [mul_le_mul_of_nonneg_left d hp.1.le]

theorem small (l : 2 ≤ h) :
    (h:ℝ)*(h+1)*(threshold-D true h) ≤ 1/125 := by
  induction h, l using Nat.le_induction with
  | base =>
    norm_num
    linarith only [contraction 1,StaggerBound.sharp_excess]
  | succ h a ih =>
    have k : (2:ℝ) ≤ h := by exact_mod_cast a
    have b : ((h:ℝ)+1)*(h+1+1) ≤ 10*h*(h+1) := by nlinarith only [k,sq_nonneg (h:ℝ)]
    have e := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (width_lt h).le)
    rw [Nat.cast_succ]
    linarith only [ih,e,mul_le_mul_of_nonneg_left (contraction h)
      (by positivity : 0 ≤ ((h:ℝ)+1)*(h+1+1))]

theorem below (p : 0 < h) : c h < threshold :=
  (below_width true p).trans (width_lt h)

theorem crossing (p : 0 < h) : band true (c h) h :=
  ⟨p,Or.inr (GroundStates.staircase.2.1.monotone (Nat.sub_le h 1)),le_rfl⟩

theorem reserve (p : 0 < h) : 2*(threshold-c h)*h + gain (c h) h ≤ 9/160 - 1/400 := by
  have e : threshold - c h ≤ ((h:ℝ)+1)*(threshold-D true h) := by
    unfold c LineRigidity.crossing
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (sub_nonneg.mpr (width_lt (h+1)).le)]
  by_cases a : h = 1
  · subst h
    rw [gain,unit,sub_self]
    norm_num at e ⊢
    linarith only [e,StaggerBound.sharp_excess]
  have b := gain_bound (below p).le h
  linarith only [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) h),
    small (by omega : 2 ≤ h),StaggerBound.sharp_excess,b]

theorem enough (p : 0 < n) (u : n ≤ h) (a : J-threshold ≤ 1/(800*n)) :
    2*(J-c h)*n ≤ 9/160 - gain (c h) h := by
  have l := p.trans_le u
  have r : (n:ℝ) ≤ h := by exact_mod_cast u
  have b : (0:ℝ) < n := by exact_mod_cast p
  linarith only [reserve l,(le_div_iff₀ (by positivity)).mp a,
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (below l).le)]

end Dipolar.SupportMargin
