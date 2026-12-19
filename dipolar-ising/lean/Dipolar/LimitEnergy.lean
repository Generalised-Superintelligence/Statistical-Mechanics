module

public import Dipolar.LimitReduction

/-!
# The vertical adjacent pair at the accumulation exchange

To compare the pair with the mixed-difference cutoff, one needs
a short alternating sum and a third moment bound. The first
moment and the zeroth moment nearly cancel.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.PlaneEnergy Dipolar.Moments Dipolar.WidthKernel
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.KernelBounds
open Dipolar.CheckerSelection (single)
open Dipolar.StrongPlaquette (c₁)
open Dipolar.RectangleSplit (side)
open Dipolar.StaggeredSelection (zetaThree)
namespace Dipolar.LimitEnergy

def total := ∑' n : ℕ, kernel true (n+1)
def spinCost := 3*zetaThree - 4*total
def pairCost (J : ℝ) := 2*spinCost - 4 + 4*J
def edgeCost (J : ℝ) := 4*(J-total)

theorem representation : total = ∫ t, weight true t * (1-ratio true t) ∂law true := by
  have a : 0 ≤ total := tsum_nonneg (fun n => (kernel_pos true n).le)
  rw [integral_eq_lintegral_of_nonneg_ae ((weighted_valid true).mono fun _ h =>
    mul_nonneg h.1.le (sub_nonneg.mpr h.2.2.le)) (data true).finite.aestronglyMeasurable,
    first_difference,← ENNReal.ofReal_tsum_of_nonneg (fun n => (kernel_pos true n).le) (kernel_sum true)]
  exact (ENNReal.toReal_ofReal a).symm

theorem positive : 0 < edgeCost threshold := by
  apply mul_pos (by norm_num : (0:ℝ) < 4)
  rw [StaggerBound.threshold_eq,representation,
    ← integral_sub StaggerBound.integrable (data true).finite]
  refine SideGap.strict (StaggerBound.integrable.sub (data true).finite) ?_
  filter_upwards [weighted_valid true] with t v
  exact sub_pos.mpr (mul_lt_of_lt_one_right v.1 (sub_lt_self _ v.2.1))

theorem horizontal : total + SideSum.total 1 = 2 * D true 1 := by
  rw [representation,SideTransform.representation,D,widths,← integral_const_mul,
    ← integral_add (data true).finite (SideTransform.finite _)]
  apply integral_congr_ae
  filter_upwards [valid true] with t v
  obtain ⟨a,b,c⟩ := v
  have h := sub_pos.mpr c
  unfold weight SideTransform.value SideTransform.poly profile
  field_simp
  ring

theorem tied : spinCost = single + 8 * (c₁ - D true 1) := by
  have e : single = -4 * bulk neel c₁ := rfl
  unfold spinCost
  linarith only [e,StaggeredSelection.vertical,AxisCutoff.half,AxisCutoff.column,
    SideSum.sum (by decide : 0 < 1),horizontal]

theorem auxiliary : spinCost - single =
    -side 1 - 4*(threshold-c₁) + edgeCost threshold := by
  rw [edgeCost,tied]
  linarith only [horizontal,SideSum.sum (by decide : 0 < 1)]

theorem reference : -4 * CheckerBound.reference threshold 0 = spinCost := by
  rw [tied,CheckerBound.reference,LineGain.gain,LineGain.origin,PlaneEnergy.first,
    CheckerSelection.single,StrongPlaquette.c₁,bulk,bulk]
  simp only [neel,SpectralGap.sign_zero,SpectralGap.sign_one]
  ring

theorem residual : threshold - 2*total + kernel true 1 ≤ 400/361 * kernel true 3 := by
  have e : kernel true 1 = ∫ t, amplitude true t ∂law true := by
    simpa using PhysicalMix.representation true 0
  have ia : Integrable (amplitude true) (law true) := by
    simpa using PhysicalMix.term_integrable true 0
  have u := PhysicalMix.representation true 2
  norm_num at u
  have b := (data true).finite.const_mul (2:ℝ)
  have l : Integrable (fun t => weight true t - 2*(weight true t*(1-ratio true t))) (law true) :=
    StaggerBound.integrable.sub b
  rw [StaggerBound.threshold_eq,representation,e,u,← integral_const_mul,← integral_const_mul,
    ← integral_sub StaggerBound.integrable b,← integral_add l ia]
  apply integral_mono_ae ((StaggerBound.integrable.sub b).add ia)
    ((PhysicalMix.term_integrable true 2).const_mul _)
  filter_upwards [valid true,half_gap] with t v q
  have a := q.trans StaggerBound.exp_bound
  have r : (19/20:ℝ)^2 ≤ (1-ratio true t)^2 := by gcongr; linarith only [a]
  have m := sub_pos.mpr v.2.2
  have h := mul_le_mul_of_nonneg_left r (mul_pos v.1 (pow_pos v.2.1 2)).le
  change weight true t - 2*(weight true t*(1-ratio true t)) + amplitude true t ≤
    400/361 * (amplitude true t * ratio true t ^ 2)
  unfold weight
  field_simp
  linarith only [h]

def terms : List ExactPowers.Term :=
  [(1,1), (2,-2), (5,2), (10,-2), (17,2), (26,-2), (37,2), (50,-2),
   (65,2), (82,-2), (101,2), (122,-2), (145,2), (170,-2)]

set_option maxHeartbeats 1500000 in
theorem first_bound : 427/1000 < kernel true 1 := by
  have h := WallConstants.transverse (le_refl (1:ℝ))
  have e : ExactPowers.value terms =
      2 * ∑ n ∈ Finset.range 14, WallConstants.term 1 n - WallConstants.term 1 0 := by
    rw [show (1:ℝ) = ↑(1:ℕ) by norm_num]
    simp only [WallConstants.power,Finset.sum_range_succ]
    norm_num [ExactPowers.value,terms]
    ring
  have a : 427000000 < ExactPowers.certificate terms := by decide +kernel
  have b := ExactPowers.bound terms
  have c : (427000000:ℝ) < ExactPowers.certificate terms := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have u := WallConstants.paired (le_refl (1:ℝ)) 14
  norm_num at u
  rw [h.2,← h.1.sum_add_tsum_nat_add 14]
  linarith only [e,b,c,u]

theorem cutoff : pairCost threshold < 3021/2000 := by
  rw [pairCost,spinCost]
  linarith only [AxisCutoff.estimate,StaggeredSelection.vertical,residual,first_bound,
    WallConstants.third]

theorem preferred : pairCost threshold < spinCost := by
  have l : threshold < 444/1000 := by linarith only [FirstKernel.first,StaggerBound.sharp_excess]
  rw [pairCost,spinCost]
  linarith only [AxisCutoff.estimate,StaggeredSelection.vertical,residual,first_bound,
    WallConstants.third,l]

end Dipolar.LimitEnergy
