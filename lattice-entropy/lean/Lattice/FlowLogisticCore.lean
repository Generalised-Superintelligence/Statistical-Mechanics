module

public import Continuum.ChordDensityResolvent

/-!
# Thermal occupation and the odd phase multiplier
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Lattice.FlowLogistic

def p (s : ℝ) : ℝ := 1/(1+exp s)

/-- The removable choice at zero is zero, by real division. -/
def c (d : ℝ) : ℝ := (exp d+1)/(exp d-1)

def cδ (δ d : ℝ) : ℝ := if δ ≤ |d| then c d else 0

def interaction (s r : ℝ) : ℝ := p s+p r-2*p s*p r

def residue (δ d s : ℝ) : ℝ := interaction (s+d) s-(p s-p (s+d))*cδ δ d

theorem p_continuous : Continuous p := by
  unfold p
  exact continuous_const.div₀ (continuous_const.add continuous_exp) (fun s => by positivity)

theorem p_nonneg (s : ℝ) : 0 ≤ p s := by unfold p; positivity

theorem p_le_one (s : ℝ) : p s ≤ 1 := by
  unfold p
  rw [div_le_iff₀ (by positivity)]
  linarith [exp_pos s]

theorem interaction_nonneg (s r : ℝ) : 0 ≤ interaction s r := by
  rw [interaction,show p s+p r-2*p s*p r = p s*(1-p r)+p r*(1-p s) by ring]
  exact add_nonneg (mul_nonneg (p_nonneg _) (sub_nonneg.mpr (p_le_one _)))
    (mul_nonneg (p_nonneg _) (sub_nonneg.mpr (p_le_one _)))

@[simp] theorem c_zero : c 0 = 0 := by simp [c]

theorem c_odd (d : ℝ) : c (-d) = -c d := by
  by_cases hd : d=0
  · simp [hd]
  have he : exp d ≠ 1 := fun e => hd ((exp_eq_one_iff _).mp e)
  have hn : exp d-1 ≠ 0 := sub_ne_zero.mpr he
  have hi : (exp d)⁻¹-1 ≠ 0 := by
    rw [← exp_neg,sub_ne_zero]
    exact fun h => hd (neg_eq_zero.mp ((exp_eq_one_iff _).mp h))
  rw [c,c,exp_neg]
  field_simp [hn,hi,exp_ne_zero d]
  ring

theorem c_bound_pos {d : ℝ} (hd : 0 < d) : |c d| ≤ 1+2/d := by
  have h : d ≤ exp d-1 := by linarith [add_one_le_exp d]
  have hpos : 0 < exp d-1 := hd.trans_le h
  have hc : 0 ≤ c d := div_nonneg (by positivity) hpos.le
  rw [abs_of_nonneg hc]
  have he : c d = 1+2/(exp d-1) := by
    unfold c
    field_simp [hpos.ne']
    ring
  rw [he]
  linarith [div_le_div_of_nonneg_left (by norm_num : 0 ≤ (2:ℝ)) hd h]

theorem c_bound {d : ℝ} (hd : d ≠ 0) : |c d| ≤ 1+2/|d| := by
  rcases lt_or_gt_of_ne hd with h|h
  · have hneg := c_bound_pos (neg_pos.mpr h)
    simpa only [c_odd,abs_neg,abs_of_neg h,neg_neg] using hneg
  · rw [abs_of_pos h]
    exact c_bound_pos h

theorem phase_identity {s r : ℝ} (h : s ≠ r) :
    interaction s r = (p r-p s)*c (s-r) := by
  have hs : 0 < 1+exp s := by positivity
  have hr : 0 < 1+exp r := by positivity
  have hd : exp s-exp r ≠ 0 := sub_ne_zero.mpr (exp_injective.ne h)
  unfold interaction p c
  rw [exp_sub]
  field_simp [hs.ne',hr.ne',exp_ne_zero r,hd]
  ring

theorem residue_eq_zero {δ d : ℝ} (hδ : 0 < δ) (h : δ ≤ |d|) (s : ℝ) :
    residue δ d s = 0 := by
  have hd : d ≠ 0 := by intro e; simp [e] at h; linarith
  have hsd : s+d ≠ s := by intro e; apply hd; linarith
  rw [residue,cδ,ite_eq_left h,phase_identity hsd,add_sub_cancel_left,sub_self]

theorem residue_eq_interaction {δ d : ℝ} (h : |d| < δ) (s : ℝ) :
    residue δ d s = interaction (s+d) s := by simp [residue,cδ,h.not_ge]

theorem cδ_measurable (δ : ℝ) : Measurable (cδ δ) := by
  unfold cδ
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    (by unfold c; fun_prop) measurable_const

end Lattice.FlowLogistic
