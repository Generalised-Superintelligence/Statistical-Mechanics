module

public import Dipolar.StripeContact

/-!
# Bounding an edge coefficient by a polynomial on the geometric ratio

The central part has moments 2/(n+1)^2. A constant suffices on the
other frequencies, where the ratio is at most 1/400. All errors are
one-sided, including the contribution from those other frequencies.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Finset
open Dipolar.EdgeMean Dipolar.ZeroMode Dipolar.PhysicalMix
open Dipolar.FirstKernel (term transverse)
open Dipolar.HermiteWeights (H raw)

namespace Dipolar.Quadrature

def Minorant (f : ℝ → ℝ) (l : ℝ) : Prop :=
  ∃ g a, HasMoment g a ∧ l ≤ a ∧ ∀ r, 0 < r → r < 1 → g r ≤ f r

def radial (r : ℝ) := 2*r^4*(1-r^2) / (HermiteWeights.scale 2 r * (1-r+r^2))

variable {f : ℝ → ℝ} {x a : ℝ} {n : ℕ}

theorem crude : Periodization.kernel false 1 ≤ 7 := by
  obtain ⟨s,e⟩ := transverse false
  have b (i : ℕ) : term false i ≤ 4/(i+1) - 4/((i+1:ℕ)+1) := by
    simp only [term,FirstKernel.sign,Bool.false_eq_true,ite_false,one_pow,one_mul,
      Wave.coefficient,Nat.cast_add,Nat.cast_one,one_pow]
    apply le_trans (Real.rpow_le_rpow_of_exponent_le
      (by nlinarith : (1:ℝ) ≤ 1+(i:ℝ)^2) (by norm_num : -(3/2:ℝ) ≤ -1))
    rw [rpow_neg_one]
    field_simp
    nlinarith only [sq_nonneg ((i:ℝ)-1/2)]
  have t : ∑' i, term false i ≤ 4 := by
    apply s.tsum_le_of_sum_range_le
    intro m
    refine (sum_le_sum fun i _ => b i).trans ?_
    rw [sum_range_sub' (fun i : ℕ => (4:ℝ)/(i+1))]
    simp
    positivity
  have z : term false 0 = 1 := by norm_num [term,FirstKernel.sign,Wave.coefficient]
  linarith only [e,t,z]

theorem lower (i : Integrable (weighted f) (law false)) (v : Minorant f x)
    (k : ∀ r, 0 < r → r < 1 → 0 ≤ f r) : x ≤ mean f := by
  obtain ⟨_,_,w,d,p⟩ := v
  have a := EdgeMean.lower (b := 0) i w p (fun r t b => k r t (by linarith))
  linarith only [d,a]

theorem positive (p : 1 ≤ n) (v : Minorant (raw 2 n) x) : x ≤ H 2 n :=
  lower (HermiteWeights.integrable _ p) v (fun _ a b => (HermiteWeights.bounded _ a b p).1)

theorem upper (p : 1 ≤ n) (v : Minorant (fun r => -(raw 2 n r)) x)
    (k : ∀ r, 0 < r → r ≤ 1/400 → raw 2 n r ≤ a) (t : 0 ≤ a) :
    H 2 n ≤ -x + 5*a := by
  obtain ⟨_,_,w,d,q⟩ := v
  have e : weighted (fun r => -(raw 2 n r)) = fun y => -(weighted (raw 2 n) y) :=
    funext fun _ => mul_neg _ _
  have i : Integrable (weighted (fun r => -(raw 2 n r))) (law false) := by
    rw [e];exact (HermiteWeights.integrable _ p).neg
  have l := EdgeMean.lower (b := -a) i w q (fun r t u => neg_le_neg (k r t u))
  rw [mean,e,integral_neg] at l
  unfold H mean
  linarith only [d,l,mul_le_mul_of_nonneg_right crude t]

theorem radial_pos (r : ℝ) (p : 0 < r) (b : r < 1) : 0 ≤ radial r := by
  have z := sub_pos.mpr b
  have k : 0 < 1-r^2 := by nlinarith
  unfold radial HermiteWeights.scale
  positivity

theorem radial_int : Integrable (weighted radial) (law false) := by
  apply EdgeMean.bounded (b := 4) (by unfold radial HermiteWeights.scale; fun_prop)
  intro r p b
  refine ⟨radial_pos r p b,?_⟩
  have a : 1/2 ≤ 1-r+r^2 := by nlinarith [sq_nonneg (r-1/2)]
  have u := mul_le_mul (HermiteWeights.scale_ge 2 p.le) a (by norm_num)
    (by unfold HermiteWeights.scale;positivity)
  rw [radial,div_le_iff₀ (by linarith)]
  have t := mul_le_mul (pow_le_one₀ p.le b.le (n := 4))
    (sub_le_self 1 (sq_nonneg r)) (by nlinarith) zero_le_one
  linarith only [u,t]

theorem remainder (v : Minorant radial a) (u : 1/2 ≤ cos x) :
    a * HermiteEdge.nodes 2 x ≤ StripeContact.R 2 x := by
  have m := lower radial_int v radial_pos
  have e := HermiteEdge.nonnegative 2 x
  apply le_trans (mul_le_mul_of_nonneg_right m e)
  rw [mean,← integral_mul_const]
  apply integral_mono_ae (radial_int.mul_const _) (StripeContact.integrated (by decide : 1 ≤ 2) x).1
  filter_upwards [valid false] with k hk
  obtain ⟨h,p,b⟩ := hk
  have z := EdgeSeries.denominator p b (cos_le_one x)
  have t : 0 < HermiteWeights.scale 2 (ratio false k) := by unfold HermiteWeights.scale;positivity
  change amplitude false k * radial (ratio false k) * _ ≤
    amplitude false k * HermiteEdge.rest 2 x (ratio false k)
  rw [mul_assoc,radial,HermiteEdge.rest,div_mul_eq_mul_div,← pow_mul]
  apply mul_le_mul_of_nonneg_left _ h.le
  apply div_le_div_of_nonneg_left
  · have j : 0 < 1-ratio false k ^ 2 := by nlinarith
    positivity
  · positivity
  · apply mul_le_mul_of_nonneg_left _ t.le
    nlinarith only [mul_le_mul_of_nonneg_left u p.le]

end Dipolar.Quadrature
