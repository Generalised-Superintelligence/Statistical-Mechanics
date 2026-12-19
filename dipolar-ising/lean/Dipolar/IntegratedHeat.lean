module

public import Dipolar.HeatAverage

/-!
# Integrating the two lower bounds

The interchange uses absolute summability of the physical inverse
cube rather than a uniform estimate on the heat kernels at time zero.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open Dipolar.PlaneKernel Dipolar.HeatAverage Dipolar.FilterAverage
open Dipolar.Torus Dipolar.Stationary Dipolar.SpectralLaw Dipolar.HeatPolynomial

namespace Dipolar.IntegratedHeat

def piece (ν : ProbabilityMeasure Space) (a : Site) (s : ℝ) :=
  density s * exp (-(radiusSq a * s)) * coefficient ν a

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}

theorem zero (ν : ProbabilityMeasure Space) : coefficient ν (0,0) = 0 := by
  have e (t : Space) : mode (0,0) t = 1 := mode_zero t
  simp [coefficient,SpectralGap.product,SpectralGap.sign_zero,e]

theorem int_piece (ν : ProbabilityMeasure Space) (a : Site) :
    IntegrableOn (piece ν a) (Ioi 0) := by
  by_cases h : a = (0,0)
  · unfold piece; simp [h,zero,IntegrableOn]
  exact (radial_int h).mul_const _

theorem val_piece (ν : ProbabilityMeasure Space) (a : Site) :
    (∫ s in Ioi 0, piece ν a s) = interaction a * coefficient ν a := by
  by_cases h : a = (0,0)
  · simp [h,piece,zero]
  rw [← radial_eq h,← integral_mul_const]
  rfl

theorem norm_series (ν : ProbabilityMeasure Space) :
    Summable (fun a => ∫ s in Ioi 0, ‖piece ν a s‖) := by
  refine (PlaneKernel.summable.mul_right 4).of_nonneg_of_le (fun _ => integral_nonneg fun _ =>
    norm_nonneg _) fun a => ?_
  by_cases h : a = (0,0)
  · simp [h,piece,zero,origin]
  rw [← radial_eq h,← integral_mul_const]
  refine integral_mono_ae (int_piece ν a).norm ((radial_int h).mul_const _) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  have b := mul_nonneg (density_nn hs) (exp_pos (-(radiusSq a * s))).le
  rw [piece,norm_mul,Real.norm_of_nonneg b]
  exact mul_le_mul_of_nonneg_left (coefficient_bound ν a) b

theorem sum_piece (ν : ProbabilityMeasure Space) (s : ℝ) :
    ∑' a, piece ν a s = density s * average ν s := by
  simp only [piece,HeatAverage.average,mul_assoc,tsum_mul_left]

theorem integrable (ν : ProbabilityMeasure Space) :
    IntegrableOn (fun s => density s * average ν s) (Ioi 0) := by
  have h := sum_integrable (int_piece ν) (norm_series ν)
  simp_rw [sum_piece] at h
  exact h

theorem energy_identity (inv : Invariant μ) (p : Represents (pair μ) ν) :
    (∫ s in Ioi 0, density s * average ν s) = 2 * PlaneEnergy.residual (pair μ) := by
  have r := SpectralGap.excess_sum (correlation inv)
  have u : Summable (fun a => interaction (SpectralGap.reflect a) *
      SpectralGap.excess (pair μ) (SpectralGap.reflect a)) :=
    r.comp_injective SpectralGap.reflect.injective
  have e (a : Site) : interaction a * coefficient ν a =
      (interaction a * SpectralGap.excess (pair μ) a + interaction (SpectralGap.reflect a) *
        SpectralGap.excess (pair μ) (SpectralGap.reflect a)) / 2 := by
    rw [coefficient,← integral_const_mul,SpectralGap.paired (correlation inv) p]
  simp_rw [← sum_piece,← integral_tsum_of_summable_integral_norm (int_piece ν)
    (norm_series ν),val_piece,e]
  rw [tsum_div_const,r.tsum_add u,SpectralGap.reflect.tsum_eq
    (fun a => interaction a * SpectralGap.excess (pair μ) a),PlaneEnergy.residual]
  ring

def reserved (s : ℝ) := (Ioi (1:ℝ)).indicator (fun t => exp (-2*t) * (25/16)) s

theorem reserved_int : IntegrableOn reserved (Ioi 0) :=
  ((integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 1).mul_const (25/16))).integrableOn

theorem reserved_floor : (25/256:ℝ) ≤ ∫ s in Ioi 0, reserved s := by
  have u : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have p : (1:ℝ)/8 ≤ exp (-2) := by
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  unfold reserved
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr u,integral_mul_const,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0),mul_one]
  linarith only [p]

theorem split_bound (inv : Invariant μ) (p : Represents (pair μ) ν) {s : ℝ} (hs : 0 < s) :
    reserved s * slack μ + density s * MixedSymbol.difference s (π/2) ^ 2 * bias μ ≤
      density s * average ν s := by
  have q := exp_pos (-s)
  by_cases a : 1 < s
  · have small : exp (-s) ≤ 3/8 := by
      rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos s)]
      linarith only [exp_one_gt_d9,exp_le_exp.mpr a.le]
    have h := mul_le_mul_of_nonneg_left
      (HeatAverage.lower inv p hs (d := 5/4*exp (-s)) (by positivity) (lower_base q small)) (density_nn hs)
    rw [reserved,indicator_of_mem a]
    have e : exp (-2*s) * (25/16) = (5/4 * exp (-s))^2 := by
      rw [show -2*s = -s + -s by ring,exp_add]
      ring
    rw [e]
    linarith only [h,mul_nonneg (sub_nonneg.mpr (density_lower a.le))
      (mul_nonneg (sq_nonneg (5/4 * exp (-s))) (slack_nn inv))]
  · have h := mul_le_mul_of_nonneg_left
      (HeatAverage.lower inv p hs (le_refl 0)
        (fun n => div_nonneg (positive_base q n) (GaussianProduct.central q _).le)) (density_nn hs)
    rw [reserved,indicator_of_notMem a]
    linarith only [h]

end Dipolar.IntegratedHeat
