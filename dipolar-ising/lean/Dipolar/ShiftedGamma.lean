module

public import Dipolar.Midpoint
public import Dipolar.LogMoment
public import Dipolar.OddTail

/-!
# First four moments at the midpoint

Each power z^j of the approximating polynomial simply shifts the decay
rate (2+j)m in the gamma integral. The resulting moment is a rational
multiple of m^(−k−2). The same coefficients work for every h ≥ 2.
-/

@[expose] public section
noncomputable section
open Real Dipolar.TailMoments Dipolar.ZeroMode Dipolar.LogMoment Dipolar.Midpoint
open Dipolar.OddTail (term)

namespace Dipolar.ShiftedGamma

def integrated (k : ℕ) : ℝ :=
    (997089/1000000) * (4*((k:ℝ)+1) / (2+(0:ℝ))^(k+2)) +
    (-3884356/1000000) * (4*((k:ℝ)+1) / (2+(1:ℝ))^(k+2)) +
    (8677648/1000000) * (4*((k:ℝ)+1) / (2+(2:ℝ))^(k+2)) +
    (-12806700/1000000) * (4*((k:ℝ)+1) / (2+(3:ℝ))^(k+2)) +
    (12023861/1000000) * (4*((k:ℝ)+1) / (2+(4:ℝ))^(k+2)) +
    (-6404061/1000000) * (4*((k:ℝ)+1) / (2+(5:ℝ))^(k+2)) +
    (1459202/1000000) * (4*((k:ℝ)+1) / (2+(6:ℝ))^(k+2))
def approx (h k : ℕ) (r : ℝ) :=
  point (width h*2) k r * P (exp (-(width h)*(-log r)))

variable {h : ℕ} {r : ℝ}

theorem shift (m r : ℝ) (k j : ℕ) :
    point (m*(2+j)) k r = point (m*2) k r * exp (-m*(-log r))^j := by
  unfold point
  rw [← exp_nat_mul,show -(m*(2+(j:ℝ))-1)*(-log r) =
    -(m*2-1)*(-log r) + (j:ℝ)*(-m*(-log r)) by ring,exp_add]
  ring

theorem value (w : 2 ≤ h) (k : ℕ) :
    HasMoment (approx h k) (integrated k / (width h)^(k+2)) := by
  have p : (2:ℝ) ≤ h := by exact_mod_cast w
  have u (j : ℕ) := LogMoment.value k (show 2 ≤ width h*(2+j) by
    unfold width
    nlinarith [Nat.cast_nonneg (α:=ℝ) j])
  have v := ((((((((u 0).smul (997089/1000000)).add
    ((u 1).smul (-3884356/1000000))).add
    ((u 2).smul (8677648/1000000))).add
    ((u 3).smul (-12806700/1000000))).add
    ((u 4).smul (12023861/1000000))).add
    ((u 5).smul (-6404061/1000000))).add
    ((u 6).smul (1459202/1000000)))
  convert v using 1
  · funext r
    simp only [shift,approx,P]
    ring
  · simp only [integrated,mul_pow]
    ring

theorem first : 1004/1000 * integrated 1 ≤ 435/1000 := by norm_num [integrated]
theorem third : 300/1000 ≤ 94/100 * integrated 3 := by norm_num [integrated]
theorem fifth : 140/1000 ≤ 94/100 * integrated 5 := by norm_num [integrated]
theorem seventh : 50/1000 ≤ 94/100 * integrated 7 := by norm_num [integrated]

theorem base (p : 0 < r) (k h : ℕ) :
    term h k (-log r) = point (width h*2) k r * (1 / HermiteWeights.scale h r) := by
  have a : width h*2-1 = (↑(2*h:ℕ):ℝ) := by unfold width;push_cast;ring
  rw [OddTail.term,OddTail.factor,neg_neg,exp_log p,point,a,neg_mul_neg,exp_nat_mul,exp_log p]
  ring

theorem enclosure (w : 2 ≤ h) (p : 0 < r) (q : r < 1) (k : ℕ) :
    94/100 * approx h k r ≤ term h k (-log r) ∧
      term h k (-log r) ≤ 1004/1000 * approx h k r := by
  have a := neg_nonneg.mpr (log_nonpos p.le q.le)
  have g := Midpoint.enclosure w a
  rw [neg_neg,exp_log p] at g
  have j : 0 ≤ point (width h*2) k r := by unfold point;positivity
  rw [base p,approx,mul_left_comm (94/100:ℝ),mul_left_comm (1004/1000:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left g.1 j,mul_le_mul_of_nonneg_left g.2 j⟩

end Dipolar.ShiftedGamma
