module

public import Dipolar.SecondSymbol
public import Dipolar.ColumnCriterion

/-!
# From angular curvature to a local energy penalty
-/

@[expose] public section
noncomputable section
open Real Dipolar.SecondPolynomial Dipolar.SecondData
open Finset MeasureTheory
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.Torus Dipolar.SpectralLaw Dipolar.FilterMoments Dipolar.Neighbours
open Dipolar.LocalTriangle (test planar localCost)
open Dipolar.OrdinaryWitness (corner)
open Dipolar.FirstBand (s)
open scoped Classical
open Dipolar.HermiteWeights (short long H)
namespace Dipolar.SecondPrice

def Htest (x : Config) := test (-1) (1,0) (2,0) x
def Vtest (x : Config) := test (-1) (0,1) (0,2) x
def raw (x : Config) :=
  225/4 * defect x + 390/4 * (Htest x + Vtest x) + 44 * planar 1 2 x + 15 * planar 2 2 x

@[fun_prop] theorem h_cont : Continuous Htest := by unfold Htest;fun_prop
@[fun_prop] theorem v_cont : Continuous Vtest := by unfold Vtest;fun_prop
@[fun_prop] theorem raw_cont : Continuous raw := by unfold raw;fun_prop

theorem hn (x : Config) : 0 ≤ Htest x := LocalTriangle.test_nn (Or.inr rfl) _ _ _
theorem vn (x : Config) : 0 ≤ Vtest x := LocalTriangle.test_nn (Or.inr rfl) _ _ _

theorem pn (a : ℕ) (x : Config) : 0 ≤ planar a 2 x :=
  div_nonneg (add_nonneg (OrdinaryPrice.mono ..) (OrdinaryPrice.mono ..)) (by norm_num)

theorem expansion (x : Config) :
    localCost 2 x = (H 2 2 - H 2 3 - 2*H 2 4)*(Htest x + Vtest x) +
      H 2 3 * planar 1 2 x + H 2 4 * planar 2 2 x := by
  have r : LocalTriangle.axial 2 x = Htest x + Vtest x := by
    rw [LocalTriangle.axial,sum_range_succ]
    change LocalTriangle.axial 1 x + _ = _
    rw [LocalTriangle.axial_one,zero_add]
    rfl
  unfold localCost TriangleLift.balance
  norm_num [short,long,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,
    TriangleLift.small,TriangleLift.split,LocalTriangle.axial_one,r]
  ring

theorem minorant (x : Config) :
    raw x ≤ 500*localCost 2 x + 225/4 * defect x := by
  have t : 390/4 ≤ 500*(H 2 2-H 2 3-2*H 2 4) := by
    linarith only [valid_data.a_min,valid_data.b_max,valid_data.c_max]
  rw [raw,expansion]
  linarith only [mul_le_mul_of_nonneg_right t (add_nonneg (hn x) (vn x)),
    mul_le_mul_of_nonneg_right valid_data.b_min (pn 1 x),
    mul_le_mul_of_nonneg_right valid_data.c_min (pn 2 x)]

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem estimate (inv : Invariant μ) :
    (∫ x, raw x ∂μ) ≤ 500 * LocalLoss.gap 2 μ := by
  obtain ⟨ν,p⟩ := spectrum inv
  have e (k : Space) : 18/10*u k ≤ LocalLoss.rest 2 k := by
    obtain ⟨x,y,h⟩ := angles k
    rw [LocalLoss.formula (by decide) h]
    have g := SecondSymbol.full x y
    unfold SecondSquare.residual X at g
    simp only [u,Corners.east,Corners.north,h,Int.cast_zero,Int.cast_one,zero_mul,one_mul,
      zero_add,add_zero]
    linarith only [g]
  have f := integral_mono (LinearFilter.integrable (ν := ν) (by fun_prop))
    (LocalLoss.integral_rest 2 ν) e
  rw [integral_const_mul] at f
  have r := integral_mono (Corners.integrable (μ := μ) raw_cont)
    (Corners.integrable (by fun_prop)) minorant
  rw [Corners.add,integral_const_mul,integral_const_mul,plaquette inv p] at r <;> try fun_prop
  rw [LocalLoss.decomposition inv p]
  linarith only [r,f]

theorem optimal {w : ℕ} (v : w = 2 ∨ w = 3) : StripeLaw.optimal (s 2) 2 (OrdinaryTie.phase w) := by
  have p : 0 < w := by omega
  rw [PatternTable.ordinary (BandCost.chosen (by decide : 1 ≤ 2))]
  exact ⟨w,(GibbsStability.widths (by decide : 0 < 2) false).mpr v,
    (GibbsStripes.shape p false _).mpr (Thermal.Patterns.reference _ _)⟩

end Dipolar.SecondPrice
