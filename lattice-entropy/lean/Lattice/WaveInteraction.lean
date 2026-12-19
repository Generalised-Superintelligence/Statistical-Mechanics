module

public import Lattice.WavePhase

/-!
# One thermal envelope for the occupation increment and phase defect
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Classical
open Lattice.FlowLogistic
open Lattice.LevelCooling (tail tail_range)
open Lattice.WavePhase (phase)
namespace Lattice.WaveInteraction

variable {T τ D x y : ℝ}

def cost (T x y : ℝ) := interaction (x/T) (y/T)

def err (T τ x y : ℝ) := (p (y/T) - p (x/T))*phase T τ (x-y) - cost T x y

theorem cost_symm (T x y : ℝ) : cost T x y = cost T y x := by
  unfold cost interaction;ring

theorem cost_pos (T x y : ℝ) : 0 ≤ cost T x y := interaction_nonneg _ _

theorem flip (T τ x y : ℝ) : err T τ x y = err T τ y x := by
  rw [err,err,show y-x=-(x-y) by ring,WavePhase.odd,cost_symm T x y]
  ring

theorem exact_phase (hT : 0 < T) (hne : x ≠ y) :
    cost T x y = (p (y/T)-p (x/T))*c ((x-y)/T) := by
  rw [cost,sub_div,phase_identity]
  exact fun e => hne ((div_left_inj₀ hT.ne').mp e)

theorem vanish (hT : 0 < T) (hτ : 0 < τ) (e : τ ≤ |x-y|) : err T τ x y = 0 := by
  rw [err,WavePhase.away hτ e,exact_phase hT (sub_ne_zero.mp (abs_pos.mp (hτ.trans_le e))),sub_self]

theorem ordered (e : y ≤ x) : p x ≤ p y := by
  unfold p
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem phase_small (hT : 0 < T) (hτ : 0 < τ) (e : 0 < x) :
    phase T τ x ∈ Icc 0 (c (x/T)) := by
  have hx := hτ.trans_le (le_max_right |x| τ)
  have hu := (show (0:ℝ) ≤ 1 by norm_num).trans (WavePhase.one_le (div_pos hx hT))
  refine ⟨mul_nonneg (div_pos e hx).le hu,?_⟩
  exact (mul_le_of_le_one_left hu (le_trans (le_abs_self _) (WavePhase.clip hτ x))).trans
    (WavePhase.decreasing (div_pos e hT)
      (div_le_div_of_nonneg_right ((le_abs_self x).trans (le_max_left _ _)) hT.le))

theorem below (hT : 0 < T) (hτ : 0 < τ) (e : y ≤ x) : |err T τ x y| ≤ cost T x y := by
  rcases e.eq_or_lt with e|e
  · subst y
    rw [err,sub_self,zero_mul,zero_sub,abs_neg,abs_of_nonneg (cost_pos _ _ _)]
  have k := phase_small hT hτ (sub_pos.mpr e)
  have g := sub_nonneg.mpr (ordered (div_le_div_of_nonneg_right e.le hT.le))
  rw [err,abs_le]
  constructor
  · linarith [mul_nonneg g k.1]
  · have r := mul_le_mul_of_nonneg_left k.2 g
    rw [← exact_phase hT e.ne'] at r
    linarith [cost_pos T x y]

theorem bounded (hT : 0 < T) (hτ : 0 < τ) (x y : ℝ) : |err T τ x y| ≤ cost T x y := by
  rcases le_total y x with h|h
  · exact below hT hτ h
  · rw [flip,cost_symm]; exact below hT hτ h

theorem change_pos (e : y ≤ x) :
    |p y - p x| ≤ min 1 |x-y| * interaction x y := by
  have a : 0 < 1 + exp y := by positivity
  have b : 0 < 1 + exp x := by positivity
  have j := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,show x+(y-x)=y by ring] at j
  have k : exp x-exp y ≤ min 1 |x-y| * (exp x+exp y) := by
    rw [abs_of_nonneg (sub_nonneg.mpr e)]
    rcases le_total 1 (x-y) with h|h
    · rw [min_eq_left h];linarith [exp_pos y]
    · rw [min_eq_right h];nlinarith [mul_nonneg (sub_nonneg.mpr e) (exp_pos y).le]
  rw [abs_of_nonneg (sub_nonneg.mpr (ordered e)),interaction_formula,p,p]
  field_simp
  linarith

theorem change (hT : 0 < T) (e : |x-y| ≤ D) :
    |p (x/T)-p (y/T)| ≤ min 1 (D/T) * cost T x y := by
  have j : |p (x/T)-p (y/T)| ≤ min 1 |x/T-y/T| * cost T x y := by
    rcases le_total (y/T) (x/T) with a|a
    · rw [abs_sub_comm];exact change_pos a
    · rw [abs_sub_comm (x/T),cost_symm];exact change_pos a
  refine j.trans (mul_le_mul_of_nonneg_right (min_le_min le_rfl ?_) (cost_pos _ _ _))
  rw [← sub_div,abs_div,abs_of_pos hT]
  exact div_le_div_of_nonneg_right e hT.le

theorem p_flip (x : ℝ) : p (-x) = 1-p x := by
  rw [p,p,exp_neg]
  have := exp_pos x
  field_simp
  ring

theorem p_tail (hT : 0 < T) (hD : 0 ≤ D) (g : |x| ≤ y+D) :
    p (y/T) ≤ 3 * tail (T+D) x := by
  let b := max y 0
  have v : 0 ≤ b := le_max_right _ _
  have j : p (y/T) ≤ exp (-(b/T)) := by
    rcases le_total 0 y with e|e
    · rw [show b = y from max_eq_left e,exp_neg,← one_div,p]
      exact one_div_le_one_div_of_le (exp_pos _) (le_add_of_nonneg_left zero_le_one)
    · rw [show b = 0 from max_eq_right e,zero_div,neg_zero,exp_zero]; exact p_le_one _
  have t : |x|/(T+D) ≤ b/T+1 := by
    calc
      _ ≤ (b+D)/(T+D) := div_le_div_of_nonneg_right
        (g.trans (add_le_add_left (le_max_left _ _) _)) (by positivity)
      _ = b/(T+D)+D/(T+D) := add_div _ _ _
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_left v hT (by linarith))
        ((div_le_one (by positivity : 0 < T+D)).mpr (by linarith))
  refine j.trans ((exp_le_exp.mpr (show -(b/T) ≤ 1 + -|x|/(T+D) from ?_)).trans ?_)
  · rw [neg_div]; linarith
  · rw [exp_add,tail]
    exact mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le

theorem envelope (hT : 0 < T) (e : |x-y| ≤ D) :
    cost T x y ≤ 6 * tail (T+D) x := by
  have hD := (abs_nonneg _).trans e
  have b := abs_le.mp e
  rw [cost,interaction]
  rcases le_total 0 x with h|h
  · have s := p_tail (x:=x) (y:=x) hT hD (by rw [abs_of_nonneg h];linarith)
    have t := p_tail (x:=x) (y:=y) hT hD (by rw [abs_of_nonneg h];linarith)
    linarith [mul_nonneg (p_nonneg (x/T)) (p_nonneg (y/T))]
  · have s := p_tail (x:=x) (y:=-x) hT hD (by rw [abs_of_nonpos h];linarith)
    have t := p_tail (x:=x) (y:=-y) hT hD (by rw [abs_of_nonpos h];linarith)
    rw [neg_div,p_flip] at s t
    linarith [mul_nonneg (sub_nonneg.mpr (p_le_one (x/T))) (sub_nonneg.mpr (p_le_one (y/T)))]

theorem increments (hT : 0 < T) (e : |x-y| ≤ D) :
    |p (x/T)-p (y/T)|^2 ≤ (6 * min 1 (D/T))^2 * tail (T+D) x := by
  have hd := (abs_nonneg _).trans e
  have q := tail_range (show 0 < T+D by positivity) x
  have r := (change hT e).trans
    (mul_le_mul_of_nonneg_left (envelope hT e) (show 0 ≤ min 1 (D/T) by positivity))
  refine (pow_le_pow_left₀ (abs_nonneg _) r 2).trans ?_
  rw [show min 1 (D/T)*(6*tail (T+D) x)=6*min 1 (D/T)*tail (T+D) x by ring,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one q.1 q.2 (by norm_num)) (sq_nonneg _)

#print axioms vanish
#print axioms bounded
#print axioms envelope
#print axioms increments

end Lattice.WaveInteraction
