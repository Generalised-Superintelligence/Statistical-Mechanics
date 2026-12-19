module

public import Dipolar.CubeBounds
public import Dipolar.HarmonicLine

/-!
# A short enclosure for the first ordinary coefficient

Keep ten positive transverse displacements. For all later ones
the ratio to the inverse cube lies between 987/1000 and one.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Dipolar.PhysicalMix Dipolar.KernelBounds Dipolar.ZeroMode
open Dipolar.EdgeMean (mean weighted)
open Dipolar.EdgeAverage (Average)
open Dipolar.Periodization (kernel)
open Dipolar.FirstBand (s)
open Dipolar.FirstKernel
open Dipolar.StaggeredSelection (cube)
namespace Dipolar.TransverseTail

theorem comparison (n : ℕ) :
    987/1000*cube (n+11) ≤ term false (n+11) ∧ term false (n+11) ≤ cube (n+11) := by
  rw [term_eq,ExactPowers.radical,cube]
  simp only [FirstKernel.sign,Bool.false_eq_true,ite_false,one_pow,one_mul]
  push_cast
  let x := (n:ℝ)+11
  have p : 0 < x := by unfold x; positivity
  have a : x^3 ≤ √((1+x^2)^3) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) 3
  have b : √((1+x^2)^3) ≤ 1000/987*x^3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h : 1+x^2 ≤ 122/121*x^2 := by
      have : 11 ≤ x := by unfold x; simp
      nlinarith
    refine (pow_le_pow_left₀ (by positivity) h 3).trans ?_
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 2 3]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  change 987/1000*(1/x^3) ≤ 1/√((1+x^2)^3) ∧ 1/√((1+x^2)^3) ≤ 1/x^3
  refine ⟨?_,one_div_le_one_div_of_le (by positivity) a⟩
  field_simp
  linarith only [b]

theorem remainder :
    987/1000*(1/221) ≤ ∑' n : ℕ, term false (n+11) ∧
      ∑' n : ℕ, term false (n+11) ≤ 1/220 := by
  have t : Summable (fun n : ℕ => term false (n+11)) :=
    (summable_nat_add_iff 11).mpr (transverse false).1
  have h := CubeBounds.has_tail 10
  have a := CubeBounds.lower 10
  have b := CubeBounds.upper (show 0 < 10 by decide)
  norm_num [CubeBounds.lo,CubeBounds.hi] at a b
  have l := h.mul_left (987/1000)
  exact ⟨(mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 987/1000)).trans
      (l.tsum_eq ▸ l.summable.tsum_le_tsum (fun n => (comparison n).1) t),
    (t.tsum_le_tsum (fun n => (comparison n).2) h.summable).trans (h.tsum_eq.trans_le b)⟩

set_option maxHeartbeats 1200000 in
theorem first :
    20248/10000 < kernel false 1 ∧ kernel false 1 < 2025/1000 := by
  have l : 2015880000 < ExactPowers.certificate ordinary := by decide +kernel
  have u : -2015881000 < ExactPowers.certificate StripConstants.series := by decide +kernel
  have a := ExactPowers.bound ordinary
  have b := ExactPowers.bound StripConstants.series
  have c : (2015880000:ℝ) < ExactPowers.certificate ordinary := by exact_mod_cast l
  have d : (-2015881000:ℝ) < ExactPowers.certificate StripConstants.series := by exact_mod_cast u
  norm_num [ExactPowers.scale] at a b
  have t : ExactPowers.value ordinary = 2 * ∑ n ∈ Finset.range 11, term false n - term false 0 := by
    norm_num [ExactPowers.value,ordinary,term_eq,FirstKernel.sign,Finset.sum_range_succ]
    ring
  have e : ExactPowers.value StripConstants.series = -ExactPowers.value ordinary := by
    norm_num [ExactPowers.value,ordinary,StripConstants.series]
    ring
  rw [(transverse false).2,← (transverse false).1.sum_add_tsum_nat_add 11]
  constructor <;> linarith only [t,e,a,b,c,d,remainder.1,remainder.2]

end Dipolar.TransverseTail
