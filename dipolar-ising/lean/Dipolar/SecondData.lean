module

public import Dipolar.SecondEnclosures
public import Dipolar.StripeBands

/-!
# Physical coefficients and two lower bounds on the remainder

For the second crossing only four nonconstant coefficients occur.
On the half of the axis nearest zero frequency a linear improvement
to the denominator bound is essential. Away from that region a
uniform estimate suffices.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.Quadrature Dipolar.SecondEnclosures Dipolar.EdgeAverage
open Dipolar.HermiteEdge Dipolar.HermiteWeights Dipolar.PhysicalMix
open Dipolar.EdgeMean (weighted mean)
open Dipolar.StripeContact (R)

namespace Dipolar.SecondData

structure Valid (a b c : ℝ) : Prop where
  a_min : 348/1000 ≤ a
  b_min : 88/1000 ≤ b
  b_max : b ≤ 91/1000
  c_min : 3/100 ≤ c
  c_max : c ≤ 306/10000

theorem one : 18/10 ≤ H 2 1 := Quadrature.positive (by decide) oneBound

theorem valid_data : Valid (H 2 2) (H 2 3) (H 2 4) := by
  refine ⟨Quadrature.positive (by decide) twoBound,Quadrature.positive (by decide) threeBound,
    ?_,Quadrature.positive (by decide) fourBound,?_⟩
  · apply le_trans (Quadrature.upper (a := (1/400)^2) (by decide) thirdBound _ (by norm_num))
    · norm_num
    intro r p u
    have s : 0 < HermiteWeights.scale 2 r := by unfold HermiteWeights.scale;positivity
    have e : raw 2 3 r = (r^2-r^6)/HermiteWeights.scale 2 r := by
      norm_num [raw,HermiteWeights.block,SineBlock.coeff];field_simp
    rw [e]
    exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) s.le).trans
      ((div_le_self (by positivity) (scale_ge _ p.le)).trans (pow_le_pow_left₀ p.le u _))
  · apply le_trans (Quadrature.upper (a := (1/400)^3) (by decide) fourthBound _ (by norm_num))
    · norm_num
    intro r p u
    have s : 0 < HermiteWeights.scale 2 r := by unfold HermiteWeights.scale;positivity
    have e : raw 2 4 r = (r^3-r^5)/HermiteWeights.scale 2 r := by
      norm_num [raw,HermiteWeights.block,SineBlock.coeff];field_simp
    rw [e]
    exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) s.le).trans
      ((div_le_self (by positivity) (scale_ge _ p.le)).trans (pow_le_pow_left₀ p.le u _))

theorem admissible : CrossingCost.Lift 2 (TriangleLift.split 2) := by
  refine ⟨by decide,TriangleLift.legal 2,?_⟩
  intro j hj
  have : j = 1 := by simp only [Finset.mem_Ico] at hj;omega
  subst j
  unfold TriangleLift.balance
  norm_num [short,long,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,
    TriangleLift.step,TriangleLift.small,TriangleLift.split]
  linarith only [valid_data.a_min,valid_data.b_max,valid_data.c_max]

def gain (r : ℝ) := r * radial r

theorem gain_int : Integrable (weighted gain) (law false) := by
  have m : Measurable (weighted gain) := by
    have e : Measurable gain := by unfold gain radial HermiteWeights.scale;fun_prop
    exact (amplitude_measurable false).mul (e.comp (ratio_measurable false))
  apply radial_int.mono' m.aestronglyMeasurable
  filter_upwards [valid false] with k h
  have a := radial_pos _ h.2.1 h.2.2
  unfold weighted gain
  rw [Real.norm_of_nonneg (mul_nonneg h.1.le (mul_nonneg h.2.1.le a))]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left a h.2.2.le) h.1.le

theorem base : 35/1000 ≤ mean radial := Quadrature.lower radial_int radialBound radial_pos

theorem tilt : 15/1000 ≤ mean gain :=
  Quadrature.lower gain_int gainBound (fun r p u => mul_nonneg p.le (radial_pos r p u))

theorem triangle (x : ℝ) {r : ℝ} (p : 0 < r) (u : r < 1) :
    radial r * (nodes 2 x / 4) ≤ rest 2 x r := by
  have a := HermiteEdge.nonnegative 2 x
  have z := EdgeSeries.denominator p u (cos_le_one x)
  have t : 0 < HermiteWeights.scale 2 r := by unfold HermiteWeights.scale;positivity
  have c : 0 < 1-r^2 := by nlinarith
  rw [radial,rest,← pow_mul,div_mul_div_comm,mul_assoc (HermiteWeights.scale 2 r)]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ t.le
  nlinarith only [sq_nonneg (1-r),mul_le_mul_of_nonneg_left (neg_one_le_cos x) p.le]

theorem coarse (x : ℝ) : 35/4000 * nodes 2 x ≤ R 2 x := by
  have a : Average radial (mean radial) := ⟨radial_int,rfl⟩
  have t : Average (rest 2 x) (R 2 x) := ⟨(StripeContact.integrated (by decide : 1 ≤ 2) x).1,rfl⟩
  apply le_trans _ ((a.mul (nodes 2 x/4)).le t fun _ p u => triangle x p u)
  linarith only [mul_le_mul_of_nonneg_right base (HermiteEdge.nonnegative 2 x)]

theorem tangent (x : ℝ) (v : 1/2 ≤ cos x) {r : ℝ} (p : 0 < r) (u : r < 1) :
    (radial r + 2*(cos x-1/2)*gain r)*nodes 2 x ≤ rest 2 x r := by
  have a := HermiteEdge.nonnegative 2 x
  have z := EdgeSeries.denominator p u (cos_le_one x)
  have t : 0 < HermiteWeights.scale 2 r := by unfold HermiteWeights.scale;positivity
  have c : 0 < 1-r^2 := by nlinarith
  have k : (1+2*(cos x-1/2)*r)*(1-2*r*cos x+r^2) ≤ 1-r+r^2 := by
    have d : 1-2*r*cos x+r^2 ≤ 1 := by
      nlinarith only [mul_le_mul_of_nonneg_left v p.le,mul_le_mul_of_nonneg_left u.le p.le]
    linarith only [mul_le_mul_of_nonneg_left d
      (show 0 ≤ 2*(cos x-1/2)*r by have := sub_nonneg.mpr v;positivity)]
  have g := sub_pos.mpr u
  rw [gain,← mul_assoc (2*(cos x-1/2)),← one_add_mul,radial,rest,← pow_mul]
  rw [mul_div_assoc',div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination 2*r^4*(1-r^2)*nodes 2 x*HermiteWeights.scale 2 r * k

theorem fine (x : ℝ) (v : 1/2 ≤ cos x) :
    (35/1000 + 3/100*(cos x-1/2))*nodes 2 x ≤ R 2 x := by
  have a : Average radial (mean radial) := ⟨radial_int,rfl⟩
  have b : Average gain (mean gain) := ⟨gain_int,rfl⟩
  have t : Average (rest 2 x) (R 2 x) := ⟨(StripeContact.integrated (by decide : 1 ≤ 2) x).1,rfl⟩
  apply le_trans _ (((a.add (b.times (2*(cos x-1/2)))).mul (nodes 2 x)).le t
    fun _ p u => tangent x v p u)
  apply mul_le_mul_of_nonneg_right _ (HermiteEdge.nonnegative 2 x)
  linarith only [base,mul_le_mul_of_nonneg_left tilt (sub_nonneg.mpr v)]

end Dipolar.SecondData
