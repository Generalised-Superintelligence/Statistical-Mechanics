module

public import Dipolar.EnergyList
public import Thermal.WeightedLevels

/-!
# Two-temperature variation of a decorated droplet
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.ThermalInput
open Dipolar.LabelSlope Dipolar.CellHamiltonian Dipolar.UniformDeletion
open Dipolar.CellInsertion Dipolar.OuterTile Dipolar.SpinWindow
open Dipolar.ThermalDisplacement
open Dipolar.BoundaryBudget (mass)
open Thermal Thermal.HullGas Thermal.HullBounds Thermal.FillingCode
open scoped Classical
namespace Dipolar.CellVariation

variable {m : ℕ} {O : OrbitPair} {c : O.Setup} {q : O.Label} {D : Finset Site}
variable {β γ w v α x b R L : ℝ}

abbrev gas (c : O.Setup) (q : O.Label) (D : Finset Site) (β w : ℝ) :=
  CellGas.model (weights c β w) q D (D.card+1)

def strength (P : Exponent) (J : ℝ) := 2 * ∑' a, ‖P.coupling J a‖

theorem strength_nn (P : Exponent) (J : ℝ) : 0 ≤ strength P J :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => norm_nonneg _)

theorem envelope (P : Exponent) (J : ℝ) (F : Finset Site) (x y : Stationary.Config) (a : Site) :
    ‖P.coupling J a * FiniteChange.loss F x y a‖ ≤ ‖P.coupling J a‖ * (F.card*4) := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (FiniteChange.bound ..) (norm_nonneg _)

theorem limited (g : Cargo (cells c) q D) :
    |energy c g| ≤ strength O.R O.J * size (gas c q D β w) g := by
  let J := O.J
  have e := (O.R.converges J (box g) q.val (view g.x)).norm
  have j := (norm_tsum_le_tsum_norm e).trans
    (e.tsum_le_tsum (envelope O.R J (box g) q.val (view g.x))
      ((O.R.coupling_sum J).norm.mul_right _))
  rw [tsum_mul_right, Real.norm_eq_abs] at j
  have k : ((box g).card:ℝ) ≤ size (gas c q D β w) g :=
    Nat.cast_le.mpr (card_le_card ((gas c q D β w).inside g))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (strength_nn O.R J))
  unfold ThermalDisplacement.energy Exponent.difference
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), strength]
  unfold J at j
  linarith only [j]

theorem price (o : 0 < β) (g : Cargo (cells c) q D) (w : ℝ) :
    CellGas.cost (weights c β w) g =
      -β * energy c g + w * CellShift.slope (ThermalInput.affine c β) q g.x (box g) := by
  rw [← price_at_tie o]
  exact CellShift.affine (ThermalInput.affine c β) q g.x (box g) 0 w

theorem change (o : 0 < β) (e : 0 < γ) (g : Cargo (cells c) q D) :
    |(gas c q D γ v).cost g - (gas c q D β w).cost g - (β-γ) * energy c g| ≤
      slopeCost c * |v-w| * size (gas c q D β w) g := by
  let z := CellShift.slope (ThermalInput.affine c β) q g.x (box g)
  have i : CellShift.slope (ThermalInput.affine c γ) q g.x (box g) = z := rfl
  change |CellGas.cost _ g - CellGas.cost _ g - _| ≤ _
  rw [price e, price o, i, show -γ * energy c g + v*z - (-β*energy c g + w*z) -
    (β-γ) * energy c g = (v-w)*z by ring, abs_mul]
  have k : ((box g).card:ℝ) ≤ size (gas c q D β w) g :=
    Nat.cast_le.mpr (card_le_card ((gas c q D β w).inside g))
  have p := zero_le_one.trans (slope_one c)
  exact (mul_le_mul_of_nonneg_left ((CellShift.bounded (ThermalInput.affine c β) q g.x (box g)).trans
    (mul_le_mul_of_nonneg_right k p)) (abs_nonneg (v-w))).trans_eq (by ring)

theorem pair (o : 0 < β) (g k : Cargo (cells c) q D) :
    (gas c q D γ v).link g k - (gas c q D β w).link g k =
      ((γ-β)/β) * (gas c q D β w).link g k := by
  change CellGas.link (weights c γ v) g k - CellGas.link (weights c β w) g k =
    ((γ-β)/β) * CellGas.link (weights c β w) g k
  simp only [CellGas.link]
  split
  · ring
  simp only [CellScore.between, CellScore.row, weights, MarkPair.pair, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  field_simp
  ring

end Dipolar.CellVariation
