module

public import Dipolar.NeelShapes

/-!
# Two distinct changes of excitation before the first tie

Coarse rational bounds suffice to separate the two exact
crossings. The vertical series and the first horizontal
coefficient have alternating tails with a known sign.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.Corners Dipolar.StrongPlaquette
open Dipolar.TiedBackground (phase)
open Dipolar.GibbsStability (exchange)
open scoped Classical
open Dipolar.PlaneEnergy (neel sign_add sign_square)
open Dipolar.EdgeBoundary (exits)
open Dipolar.CheckerSelection (cost single)
open Dipolar.ReversalEnergy (amount internal)
open Dipolar.Periodization (kernel)
open Dipolar.RectangleSplit (side)
open Dipolar.AxisCutoff (axial natural)
namespace Dipolar.NeelThresholds

def lower := c₁ - (single-NeelShapes.pair)/4
def upper := c₁ - (NeelShapes.pair-cost)/4
def terms : List ExactPowers.Term :=
  [(1,1), (2,-2), (5,2), (10,-2), (17,2), (26,-2), (37,2), (50,-2)]

set_option maxHeartbeats 800000 in
theorem first : 42/100 < kernel true 1 := by
  have h := WallConstants.transverse (le_refl (1:ℝ))
  have e : ExactPowers.value terms =
      2 * ∑ n ∈ Finset.range 8, WallConstants.term 1 n - WallConstants.term 1 0 := by
    rw [show (1:ℝ) = ↑(1:ℕ) by norm_num]
    simp only [WallConstants.power,Finset.sum_range_succ]
    norm_num [ExactPowers.value,terms]
    ring
  have a : 420000000 < ExactPowers.certificate terms := by decide +kernel
  have b := ExactPowers.bound terms
  have c : (420000000:ℝ) < ExactPowers.certificate terms := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  have u := WallConstants.paired (le_refl (1:ℝ)) 8
  norm_num at u
  rw [h.2,← h.1.sum_add_tsum_nat_add 8]
  linarith only [e,b,c,u]

theorem left : 40/100 < c₁ := by
  linarith only [WallSpectrum.identity,SideGap.positive,SideGap.upper,first]

theorem tail : ∑' n : ℕ, axial (↑(n+11:ℕ)) ≤ 0 := by
  let f := fun n : ℕ => axial (↑(n+11:ℕ))
  have t : Summable (fun n : ℕ => axial n) := AxisCutoff.summable.comp_injective Nat.cast_injective
  have s : Summable f := (summable_nat_add_iff 11).mpr t
  have e : Summable (fun k : ℕ => f (2*k)) := s.comp_injective (by intro i j h; omega)
  have o : Summable (fun k : ℕ => f (2*k+1)) := s.comp_injective (by
    intro i j h; change 2*i+1 = 2*j+1 at h; omega)
  rw [(HasSum.even_add_odd (f := f) e.hasSum o.hasSum).tsum_eq,← e.tsum_add o]
  apply tsum_nonpos
  intro n
  have z : 1/(2*(n:ℝ)+1+11)^3 ≤ 1/(2*(n:ℝ)+11)^3 := by gcongr; linarith
  simp only [f,natural,ite_eq_right (by omega : 2*n+11 ≠ 1),
    ite_eq_right (by omega : 2*n+1+11 ≠ 1)]
  norm_num [pow_add,pow_mul]
  norm_num at z
  linarith only [z]

theorem estimate : (∑' n : ℕ, axial n) < c₁ - 9/10 := by
  have t : Summable (fun n : ℕ => axial n) := AxisCutoff.summable.comp_injective Nat.cast_injective
  have p : (∑ n ∈ range 11, axial n) < c₁ - 9/10 := by
    norm_num [sum_range_succ,natural]
    linarith
  rw [t.sum_add_tsum_nat_add 11 |>.symm]
  linarith only [p,tail]

theorem bounds : 36/10 < single + 4*c₁ ∧ single + 4*c₁ < 364/100 := by
  have e : single = -4 * PlaneEnergy.bulk neel c₁ := rfl
  constructor <;> linarith only [AxisCutoff.column,AxisCutoff.half,e,SideGap.short,SideGap.positive,
    AxisCutoff.estimate,estimate,SideGap.upper]

theorem order : 0 < lower ∧ lower < upper ∧ upper < c₁ := by
  have v : c₁ < 444/1000 := WallMargin.below (by decide : 0 < 1)
  have s : (1414:ℝ)/1000 ≤ √2 := GaussianMoment.lower (by norm_num)
  have q : √2 ≤ 1415/1000 := GaussianMoment.upper (by norm_num) (by norm_num)
  have e : cost = 4*single - 16*(1-c₁) + 2*√2 := rfl
  unfold lower upper NeelShapes.pair
  constructor
  · linarith only [left,bounds.1]
  constructor <;> linarith only [v,left,s,q,e,bounds.1,bounds.2]

end Dipolar.NeelThresholds
