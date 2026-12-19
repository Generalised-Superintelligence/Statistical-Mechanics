module

public import Dipolar.ShortSums
public import Dipolar.AngleConstants

/-!
# The edge with negative mean cosine

The first three moments suffice. Keeping both terms of the
chord separates the constraints at the two ends of the interval.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.EdgeConstants Dipolar.EdgeMean Dipolar.EdgeSeries
open Dipolar.PhysicalMix Dipolar.FourierSquare Dipolar.AngularProduct
open Dipolar.Periodization (kernel)
namespace Dipolar.SharpEdge

theorem combo_outer (p : 0 ≤ r) (u : r ≤ 1/400) : 196/100 ≤ combo r := by
  rw [combo_eq p,le_div_iff₀ (positive p)]
  have b : denom r ≤ (1+1/400)*(1+(1/400:ℝ)^2)^2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by nlinarith) _) (by positivity) (by norm_num)
  have h : (1-1/400)*(1-6/400) ≤ (1-r)*(1-6*r+r^2) :=
    mul_le_mul (by linarith) (by nlinarith) (by norm_num) (by linarith)
  linarith only [b,h]

theorem curvature : 13465/10000 < EdgeInterpolation.c := by
  rw [EdgeInterpolation.c]
  obtain ⟨a,ha,v⟩ := AngleConstants.first_moment
  have r (z : ℝ) (p : 0 < z) (u : z ≤ 1/400) : 0 ≤ curve z := by
    have t : 0 < 1-z := by linarith
    exact div_nonneg (by positivity) (positive p.le).le
  linarith only [ha,lower curve_int v (fun _ p u => AngleConstants.first_le p.le u.le) r]

theorem combination : 491/1000 < EdgeInterpolation.m - 3/2 * EdgeInterpolation.c := by
  rw [EdgeInterpolation.m,EdgeInterpolation.c]
  obtain ⟨a,ha,v⟩ := AngleConstants.second_moment
  have q := lower combo_int v (fun _ p u => AngleConstants.second_le p.le u.le)
    (fun _ p u => combo_outer p.le u)
  have e : mean combo = mean edgeSlope - 3/2 * mean curve := by
    have h : weighted combo = fun p => weighted edgeSlope p - 3/2 * weighted curve p := by
      funext p; unfold weighted combo; ring
    rw [mean,h,integral_sub slope_int (curve_int.const_mul _),integral_const_mul]
    rfl
  linarith only [ha,q,e,ShortSums.ordinary]

variable {r t : ℝ}

theorem fraction (p : 0 < r) (u : r ≤ 1/20) (b : t ≤ 0) :
    8*r/((1-r^2)*(1-2*r*(1+2*t)+r^2)) ≤ 8*r+18*r^2 := by
  have a : 1-2*r ≤ (1-r^2)*(1-2*r*(1+2*t)+r^2) := by
    have h : 0 ≤ 1-r^2 := by nlinarith
    linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h p.le) b,
      mul_nonneg (show 0 ≤ r^3 by positivity) (show 0 ≤ 2-r by linarith)]
  rw [div_le_iff₀ (by linarith)]
  have q : 0 ≤ (2-36*r)*r^2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith only [q,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 8*r+18*r^2)]

theorem chord (p : 0 < r) (u : r ≤ 1/20) (a : -1 ≤ t) (b : t ≤ 0) :
    2*t * (1 + 101/100*r^2) + t*(t+1) * (8*r+18*r^2) ≤
      line r (1+2*t) - line r 1 := by
  have h : r < 1 := by linarith
  have d := denominator p h (by linarith : 1+2*t ≤ 1)
  have k : 0 < 1-r^2 := by nlinarith
  have l := denominator p h (le_refl 1)
  have e : line r (1+2*t) - line r 1 =
      2*t * (1/(1-r^2)) + t*(t+1) * (8*r/((1-r^2)*(1-2*r*(1+2*t)+r^2))) := by
    unfold line
    generalize hd : 1-2*r*(1+2*t)+r^2 = D at d ⊢
    generalize hl : 1-2*r*1+r^2 = L at l ⊢
    field_simp
    rw [← hd,← hl]
    ring
  rw [e]
  refine add_le_add (mul_le_mul_of_nonpos_left ?_ (by linarith))
    (mul_le_mul_of_nonpos_left (fraction p u b) (mul_nonpos_of_nonpos_of_nonneg b (by linarith)))
  rw [div_le_iff₀ k]
  linarith only [mul_nonneg (show 0 ≤ 1 - 101*r^2 by nlinarith) (sq_nonneg r)]

theorem mean_bound (x : ℝ) (a : -1 ≤ t) (b : t ≤ 0) (e : cos x = 1+2*t) :
    2*t*kernel true 1 + 8*(t*(t+1))*kernel true 2 +
      (202/100*t + 18*(t*(t+1)))*kernel true 3 ≤ dipole x π - EdgeInterpolation.base := by
  obtain ⟨i,v⟩ := restriction true x 0
  simp [angle,e] at i v
  have h (n : ℕ) (s : ℝ) := (PhysicalMix.term_integrable true n).const_mul s
  have g : Integrable (fun p => 2*t*(amplitude true p * ratio true p ^ 0) +
      8*(t*(t+1))*(amplitude true p * ratio true p ^ 1)) (law true) :=
    (h 0 _).add (h 1 _)
  have r0 := PhysicalMix.representation true 0
  have r1 := PhysicalMix.representation true 1
  have r2 := PhysicalMix.representation true 2
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_add] at r0 r1 r2
  rw [EdgeInterpolation.base,FourierSquare.swap π 0,v,r0,r1,r2,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_add (h 0 _) (h 1 _),
    ← integral_add g (h 2 _)]
  apply integral_mono_ae (g.add (h 2 _)) i
  filter_upwards [valid true,KernelBounds.half_gap] with p hp hu
  have l := mul_le_mul_of_nonneg_left
    (chord hp.2.1 (hu.trans StaggerBound.exp_bound) a b) hp.1.le
  simp only [Pi.add_apply,pow_one,pow_zero,mul_one]
  linarith only [l]

theorem left (x : ℝ) (a : -1 ≤ t) (b : t ≤ 0) (e : cos x = 1+2*t) :
    EdgeInterpolation.base + 857/1000*t + 55/1000 * (t*(t+1)) ≤ dipole x π := by
  have l : 2*kernel true 1 + 202/100*kernel true 3 ≤ 857/1000 := by
    linarith only [ShortSums.first,WallConstants.third]
  have h : 8*kernel true 2 + 18*kernel true 3 ≤ 55/1000 := by
    linarith only [ShortSums.second,WallConstants.third]
  linarith only [mean_bound x a b e,mul_le_mul_of_nonpos_left l b,
    mul_le_mul_of_nonpos_left h (mul_nonpos_of_nonpos_of_nonneg b (by linarith : 0 ≤ t+1))]

end Dipolar.SharpEdge
