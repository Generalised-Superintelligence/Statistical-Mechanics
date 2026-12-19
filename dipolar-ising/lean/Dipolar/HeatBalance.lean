module

public import Dipolar.HeatMargin
public import Dipolar.HeatSquare

/-!
# A heat threshold paid for by the angular margin
-/

@[expose] public section
noncomputable section
open Finset Dipolar.WindowProfile Dipolar.Frequency Dipolar.OddMesh
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)
open Dipolar.JumpCurve Dipolar.OffsetMix
open Dipolar.WideEnclosure (A loc grid)
open Dipolar.WideProfile (B)
open Dipolar.JumpPair
open Dipolar.PhysicalNode (term cost total)
open Dipolar.HeatMargin (margin)
namespace Dipolar.HeatBalance

def time (b : ℝ) (h : ℕ) := (b/width h)^2

variable {q : Zone} {x y l b : ℝ} {h i : ℕ}

theorem drift (u : Inside q (width h*x) (width h*y)) (p : 32 ≤ l) (t : l ≤ width h)
    (j : ℕ) :
    |term x y j - gap (width h*x) (width h*y) (loc h j)| ≤
    (loc h j)^2 / (10*l^2) * area (width h*x) (width h*y) := by
  have z := HeatMargin.radial p t u.limit j
  rw [term,gap,PhysicalNode.scale,PhysicalNode.scale,sub_sub_sub_cancel_left,abs_sub_comm]
  exact z

theorem control (w : 32 ≤ h) (p : 32 ≤ l) (t : l ≤ width h)
    (u : Inside q (width h*x) (width h*y)) (e : i ∈ range h) :
    value q (width h*x) (width h*y) (rounding h i) (site h i) -
      HeatMargin.shift l q*area (width h*x) (width h*y) ≤
      width h^2 * total q h x y i := by
  have a := Nat.succ_pos i
  have v : i+1 ≤ h := mem_range.mp e
  obtain ⟨f,g⟩ := legal_positions e
  have d := drift u p t (mate h i)
  rw [opposite e] at d
  have z := HeatMargin.paired u (grid a v).1 (grid a v).2 f g
    (WideControl.short_error (by omega : 20 ≤ h) a v)
    (WideControl.long_error (by omega : 20 ≤ h) a v) (drift u p t (i+1)) d
  change _ ≤ _ + width h^2 * HermiteWeights.H h (mate h i) * (_ - fee _ _ _ (site h i) _) at z
  rw [PhysicalNode.actual e] at z
  refine z.trans ?_
  rw [total,mul_add,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (PhysicalNode.recovery (FrequencyScale.rescaled (p.trans t) u.limit) h i) (sq_nonneg _))
    le_rfl

theorem bound (w : 32 ≤ h) (p : 32 ≤ l) (t : l ≤ width h)
    (u : Inside q (width h*x) (width h*y)) :
    margin l q * area (width h*x) (width h*y) ≤
      width h * (NodeComparison.gain h x y (NodeWindow.radial x y) - cost q h x y) := by
  have j := HeatMargin.transfer u p t
  rw [test,le_div_iff₀ (dim h)] at j
  have c := sum_le_sum (s:=range h) (fun _ e => control w p t u e)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,PhysicalNode.identity] at c
  have r : 0 ≤ HeatMargin.shift l q := by
    cases q <;> unfold HeatMargin.shift PriceControl.first PriceControl.last <;> dsimp <;> positivity
  have k := mul_le_mul_of_nonneg_left (show (h:ℝ) ≤ width h by unfold width;linarith)
    (mul_nonneg r (area_nn (width h*x) (width h*y)))
  apply le_of_mul_le_mul_left _ (dim h)
  unfold margin
  linarith only [k,j,c]

theorem positive (a : 0 < b) (h : ℕ) : 0 < time b h :=
  sq_pos_of_pos (div_pos a (dim h))

theorem paid (w : 32 ≤ h) (p : 32 ≤ l) (t : l ≤ width h) (a : 0 < b)
    (u : Inside q (width h*x) (width h*y)) (r : Real.sqrt Real.pi / (24 * b^3) ≤ margin l q) :
    HeatRetained.kept (time b h) x y + cost q h x y ≤
      NodeComparison.gain h x y (NodeWindow.radial x y) := by
  have z := dim h
  have v := mul_le_mul_of_nonneg_right r (area_nn (width h*x) (width h*y))
  have f := (v.trans (bound w p t u))
  rw [← le_sub_iff_add_le]
  apply le_trans (HeatRetained.ceiling (positive a h) x y)
  apply le_of_mul_le_mul_left _ z
  refine le_trans (le_of_eq ?_) f
  rw [time,Real.sqrt_sq (div_pos a z).le,area]
  field_simp

theorem five (q : Zone) : Real.sqrt Real.pi / (24 * (5:ℝ)^3) ≤ margin 60 q := by
  have v : Real.sqrt Real.pi ≤ 1773/1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [Real.pi_lt_d4]⟩
  cases q <;>
    norm_num [margin,target,HeatMargin.mesh,ProfileMesh.curvature,ProfileMesh.edge,width,
      chargeError,penalty,OffsetTaylor.limit,OffsetDerivative.bound,OffsetDerivative.lip,
      HeatMargin.shift,PriceControl.first,PriceControl.last] <;> linarith only [v]

end Dipolar.HeatBalance
