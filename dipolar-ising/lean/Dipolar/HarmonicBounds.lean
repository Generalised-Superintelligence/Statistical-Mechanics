module

public import Dipolar.TransverseTail

/-!
# Bounds on the nonzero modes in a progression

Off the zero mode the geometric ratio is at most 1/400.
We first remove the exact central mass two from the transverse
coefficient. This gives an error below 0.000063 at width two.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Dipolar.PhysicalMix Dipolar.KernelBounds Dipolar.ZeroMode
open Dipolar.EdgeMean (mean weighted)
open Dipolar.EdgeAverage (Average)
open Dipolar.Periodization (kernel)
open Dipolar.FirstBand (s)
open Dipolar.HarmonicLine
namespace Dipolar.HarmonicBounds

def err (w : ℕ) := (1/400:ℝ)^(w-1)*(400/399)
def mass := ∫ p in centralᶜ, amplitude false p ∂law false

theorem density : 248/10000 < mass ∧ mass < 25/1000 := by
  have e := (power 0).2
  norm_num at e
  rw [mass,setIntegral_compl ZeroMode.measurable EdgeMean.mass.1,e,EdgeMean.mass.2]
  constructor <;> linarith only [TransverseTail.first]

theorem central_bound {w : ℕ} (a : 0 < w) {r : ℝ} (p : 0 < r) (l : r ≤ 1/400) :
    block w r ≤ err w := by
  have e := (pow_le_of_le_one p.le (by linarith : r ≤ 1) a.ne').trans l
  unfold block err
  rw [div_le_iff₀ (by linarith)]
  refine (pow_le_pow_left₀ p.le l (w-1)).trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (by linarith only [e])

theorem corrections {w : ℕ} (a : 0 < w) :
    0 ≤ K w - π^2/(3*w^2) ∧ K w - π^2/(3*w^2) ≤ err w * mass := by
  rw [← residue a]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae (valid false)] with t v
    have p := pow_lt_one₀ v.2.1.le v.2.2 a.ne'
    exact mul_nonneg v.1.le (div_nonneg (pow_pos v.2.1 _).le (sub_nonneg.mpr p.le))
  rw [mass,mul_comm,← integral_mul_const]
  apply setIntegral_mono_ae_restrict (HarmonicLine.integrable a).integrableOn
    (EdgeMean.mass.1.mul_const _).integrableOn
  filter_upwards [ae_restrict_of_ae off_center,ae_restrict_of_ae (valid false),
    ae_restrict_mem ZeroMode.measurable.compl] with t u v r
  exact mul_le_mul_of_nonneg_left (central_bound a v.2.1 (u r)) v.1.le

theorem base : mass ≤ K 1 - π^2/(3*(1:ℕ)^2) := by
  rw [← residue (by decide : 0 < 1),mass]
  apply setIntegral_mono_ae_restrict EdgeMean.mass.1.integrableOn
    (HarmonicLine.integrable (by decide : 0 < 1)).integrableOn
  filter_upwards [ae_restrict_of_ae (valid false)] with t v
  simp only [weighted,block,Nat.sub_self,pow_zero,pow_one]
  exact le_mul_of_one_le_right v.1.le
    ((one_le_div (sub_pos.mpr v.2.2)).mpr (sub_le_self _ v.2.1.le))

theorem enclosure {w : ℕ} (a : 0 < w) :
    3.141592^2/(3*w^2) ≤ K w ∧ K w ≤ 3.141593^2/(3*w^2)+err w*(25/1000) := by
  have l : 3.141592^2/(3*(w:ℝ)^2) ≤ π^2/(3*w^2) := by gcongr; exact pi_gt_d6.le
  have u : π^2/(3*(w:ℝ)^2) ≤ 3.141593^2/(3*w^2) := by gcongr; exact pi_lt_d6.le
  have d := corrections a
  have m := mul_le_mul_of_nonneg_left density.2.le (by unfold err; positivity : 0 ≤ err w)
  constructor <;> linarith only [d,l,u,m]

theorem one : 331466/100000 < K 1 ∧ K 1 < 331494/100000 := by
  have u := (enclosure (by decide : 0 < 1)).2
  have t : (3.141592:ℝ)^2 < π^2 := by gcongr;exact pi_gt_d6
  have b := base
  norm_num [err] at u b
  constructor <;> linarith only [u,b,t,density.1]

theorem two : 16449/10000 < RunSeries.line 2 ∧ RunSeries.line 2 < 16452/10000 := by
  rw [HarmonicLine.line (by decide : 0 < 2)]
  have l := enclosure (by decide : 0 < 2)
  have u := enclosure (by decide : 0 < 4)
  norm_num [err] at l u ⊢
  constructor <;> linarith only [l,u]

theorem three : 73108/100000 < RunSeries.line 3 ∧ RunSeries.line 3 < 73109/100000 := by
  rw [HarmonicLine.line (by decide : 0 < 3)]
  have l := enclosure (by decide : 0 < 3)
  have u := enclosure (by decide : 0 < 6)
  norm_num [err] at l u ⊢
  constructor <;> linarith only [l,u]

end Dipolar.HarmonicBounds
