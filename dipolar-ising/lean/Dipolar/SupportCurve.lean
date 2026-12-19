module

public import Dipolar.SupportMargin
public import Dipolar.SymmetricTest
public import Dipolar.SharpWindow

/-!
# The lower convex envelope of the defect cost

At the exchange c_h the two widths h and h+1 tie. Tilting by the
exchange slope makes their common estimate a supporting line in
the plane of window frequency and energy. The same supporting line
works at the accumulation point and for a right-hand interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Dipolar.Stationary Dipolar.SpectralLaw
open Dipolar.CheckerMinimum Dipolar.LineGain Dipolar.LinePhase
open Dipolar.PlaneEnergy (energy)
open Dipolar.EdgeInterpolation (base)
open Dipolar.GroundStates (c)
open Dipolar.DiagonalPrice (rate misses change)
open Dipolar.Moments (threshold D)
open Dipolar.SpectralGap (cost)
open Dipolar.PatternTable (listed)

namespace Dipolar.SupportCurve

def slopeAt (J : ℝ) (h : ℕ) := 2*(J-c h)
def intercept (h : ℕ) := value (c h) h
def rangeOf (n : ℕ) (J : ℝ) := threshold ≤ J ∧ J-threshold ≤ 1/(800*n)

variable {n h k : ℕ} {J : ℝ} {μ : Measure Config} [IsProbabilityMeasure μ]

theorem stable (p : 0 < n) (a : rangeOf n J) :
    listed J = listed threshold ∧ CriticalField.minimum J 0 = base := by
  have e : (1:ℝ) ≤ n := by exact_mod_cast p
  have b := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 800)
    (show (800:ℝ) ≤ 800*n by linarith only [e])
  have v := FirstPeierls.endpoint_bounds
  exact SharpWindow.patterns a.1 (by linarith only [b,v.1,v.2,a.2])

theorem reference (J : ℝ) (k : ℕ) : CheckerBound.reference J k = base + value J k := by
  rw [← Plateau.matching]
  unfold CheckerBound.reference gain PlaneEnergy.bulk PlaneEnergy.first
  simp only [PlaneEnergy.neel,SpectralGap.sign_zero,SpectralGap.sign_one,origin]
  ring

theorem positive (q : 0 < h) (l : threshold ≤ J) : 0 < slopeAt J h :=
  mul_pos (by norm_num) (sub_pos.mpr ((SupportMargin.below q).trans_le l))

theorem support (inv : Invariant μ) (p : 0 < n) (a : rangeOf n J) (u : n ≤ h) :
    intercept h + slopeAt J h / n * μ.real (misses n) ≤ energy μ J 0 - base := by
  have q := p.trans_le u
  have e : (0:ℝ) < n := by exact_mod_cast p
  have d := mul_le_mul_of_nonneg_left (SymmetricTest.upper inv p)
    (div_nonneg (positive q a.1).le e.le)
  refine le_trans (add_le_add_right d _) ?_
  have z := TiltedHeat.lower inv (show choice (c h) h from Or.inr (SupportMargin.crossing q))
  have b := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)).trans (Corners.field inv)
  have w := mul_le_mul_of_nonneg_right (SupportMargin.enough p u a.2) b
  rw [reference] at z
  rw [sq,mul_assoc (n:ℝ) _ (cost _),← mul_add,← mul_assoc,div_mul_cancel₀ _ e.ne',
    change μ J (c h)]
  unfold slopeAt intercept
  linarith only [z,w]

theorem affine (J L : ℝ) (h : ℕ) :
    value J h = value L h + 2*(J-L)*(1/h) := by
  unfold value LineRigidity.widthEnergy
  ring

theorem left (J : ℝ) (h : ℕ) :
    value J h = intercept h + slopeAt J h * (1/h) := affine J (c h) h

theorem right (p : 0 < h) (J : ℝ) :
    value J (h+1) = intercept h + slopeAt J h * (1/↑(h+1:ℕ)) := by
  have v := (width_minimum (Or.inr (SupportMargin.crossing p)) (h+1)).2.mpr
    (.inr ⟨p,Nat.succ_pos _,.inr (.inr ⟨rfl,rfl⟩)⟩)
  rw [affine J (c h) (h+1),v]
  rfl

theorem pair (p : 0 < h) (l : threshold ≤ J) : value J (h+1) < value J h := by
  rw [right p,left J h]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_self h))
    (positive p l)) _

theorem cost_pos (p : 0 < h) (l : threshold ≤ J) : 0 < value J h :=
  mul_pos (by norm_num) (div_pos (sub_pos.mpr ((width_lt h).trans_le l)) (by positivity))

theorem vanishing (l : threshold ≤ J) : Tendsto (value J) atTop (𝓝 0) := by
  have d : Tendsto (fun h : ℕ => (2*(J-D true 1)) / (h:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with h p
    exact (cost_pos p l).le
  filter_upwards [eventually_ge_atTop 1] with h p
  rw [value,LineRigidity.widthEnergy,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [(grows true).monotone p]) (by positivity)

theorem trial {p : 0 < h} (w : band true J h) :
    energy (orbitLaw p false 1) J 0 = base + value J h :=
  (tied p (Or.inr w) w.1 (Or.inl rfl) false 0).trans (reference _ _)

theorem exchange (p : 0 < h) : rate (orbitLaw p false 1) = 1 / (h:ℝ) := by
  have r := GroundStates.staircase.2.1 (by omega : h-1 < h)
  have w : band true (c (h-1)) h := ⟨p,.inr le_rfl,r.le⟩
  have b := trial (p:=p) (SupportMargin.crossing p)
  rw [change _ _ (c (h-1)),trial w,affine (c h) (c (h-1))] at b
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 2) (sub_pos.mpr r)).ne'
  linarith only [b]

theorem energy_width (p : 0 < h) (J : ℝ) :
    energy (orbitLaw p false 1) J 0 = base + value J h := by
  rw [change _ _ (c h),trial (SupportMargin.crossing p),exchange,left J h]
  unfold intercept slopeAt
  ring

theorem frequency (p : 0 < n) (u : n ≤ h) :
    (orbitLaw (p.trans_le u) false 1).real (misses n) = (n:ℝ) / h := by
  have q := p.trans_le u
  let _ := probability q false 1
  have v := SeamPrice.covers q u
  rw [exchange,← mul_div_assoc,mul_one] at v
  refine le_antisymm ?_ v
  have a : rangeOf n threshold := ⟨le_rfl,by rw [sub_self]; positivity⟩
  have r := support (stationary q false 1) p a u
  rw [energy_width,left threshold h,mul_one_div] at r
  apply le_of_mul_le_mul_left _ (div_pos (positive q (le_refl threshold))
    (show (0:ℝ) < n by positivity))
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  linarith only [r]

end Dipolar.SupportCurve
