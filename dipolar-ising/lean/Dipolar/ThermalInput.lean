module

public import Dipolar.BinaryEnergy
public import Dipolar.StripCooling

/-!
# Parameter values for the spin tables

For a fixed crossing all lengths have been chosen without using the
temperature. The support cost in the induction is β times a positive
constant. A bare support is charged twice that amount.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.GibbsStability Dipolar.LabelSlope
open Dipolar.SpinWindow Dipolar.SpinCutoff Dipolar.CellHamiltonian
open Dipolar.BinaryEnergy Dipolar.PeriodMark Dipolar.HeatKernels
open Dipolar.MarkEnvelope (main short)
open Dipolar.BoundaryBudget (mass)
open Thermal.SquareSignal
open scoped Classical

namespace Dipolar.ThermalInput

variable {A : OrbitPair} (c : A.Setup) {β : ℝ}

def localCost := ∑ a : Cell c.d, |density c (patch a)|
def slopeCost := 1 + ∑ a : Cell c.d, |reading c (patch a)|
def alphabet := ShapeRecord.rate (Cell c.d)
def area : ℝ := (square c.d).card
def price := c.κ / (8 * area c)
def slow := main A.R c.n c.B
def fast := short A.R c.n c.B

theorem area_pos : 0 < area c := by
  unfold area
  exact_mod_cast card_pos.mpr ⟨_,center _⟩

theorem positive : 0 < price c := div_pos c.cost (mul_pos (by norm_num) (area_pos c))

theorem base : 0 ≤ alphabet c := by unfold alphabet ShapeRecord.rate; positivity

theorem local_nn : 0 ≤ localCost c := sum_nonneg fun _ _ => abs_nonneg _

theorem slope_one : 1 ≤ slopeCost c := le_add_of_nonneg_right
  (sum_nonneg fun _ _ => abs_nonneg _)

theorem unit (q : A.Label) (a : Cell c.d) :
    |reading c (patch a) - CellShift.flag (A.kind q)| ≤ slopeCost c := by
  have b : |CellShift.flag (A.kind q)| ≤ 1 := by unfold CellShift.flag; split <;> norm_num
  have r : |reading c (patch a)| ≤ ∑ u : Cell c.d, |reading c (patch u)| :=
    single_le_sum (f := fun u => |reading c (patch u)|) (fun _ _ => abs_nonneg _) (mem_univ a)
  exact (abs_sub ..).trans ((add_le_add r b).trans_eq (add_comm ..))

def affine (β : ℝ) : CellShift.Shift (weights c β) A.kind (slopeCost c) where
  nn := slope_one c
  reading _ a := CellHamiltonian.reading c (patch a)
  exact _ _ _ := by simp [weights,localTerm]
  base q i := pure_reading c q i
  ref _ _ := rfl
  norm q _ a := unit c q a
  marks _ := rfl
  pairs _ := rfl

def fields (b : 0 ≤ β) (z : ℝ) :
    CellChannels.Bounds (weights c β z) Mark.scalar (atTemp β (slow c)) (atTemp β (fast c)) :=
  MarkPair.bounds A.R c.n c.B b _ rfl

def tables (b : 0 ≤ β) : CellTest.Input (cells c) Mark State where
  d := SpinTable.code c.large
  P := weights c β
  phase := A.kind
  rep := A.rep c.data.sep
  right := c.data.right
  linear := affine c β
  binary := ⟨_,SpinTable.binary c.large⟩
  G := slopeCost c
  m := Mark.scalar
  v := atTemp β (slow c)
  r := atTemp β (fast c)
  fields := fields c b
  C := β * localCost c
  τ := β * price c
  B := 2 * (β * price c)
  c := 1
  j := c.n
  k := c.n+1

theorem scale (b : 0 ≤ β) (q : A.Label) (i : Site) (x : Cell c.d) :
    |((tables c b).P 0).localTerm i x - ((tables c b).P 0).pure q| ≤ (tables c b).C := by
  simp only [tables,weights,localTerm,zero_mul,add_zero,sub_zero,abs_mul,abs_neg,abs_of_nonneg b]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun u => |density c (patch u)|) (fun _ _ => abs_nonneg _)
      (mem_univ x)) b

theorem rate_eq : price c * area c = c.κ / 8 := by
  have w := area_pos c
  unfold price
  field_simp

theorem cheap (b : 0 ≤ β) : 0 ≤ (CellTest.data (tables c b)).L := by
  have w := zero_le_one.trans (slope_one c)
  have u := BoundaryBudget.positive (MarkEnvelope.total A.R c.n c.B)
  change 0 ≤ mass (slow c+fast c) at u
  change 0 ≤ β*localCost c + 2*slopeCost c + mass (atTemp β (slow c)+atTemp β (fast c))/2
  rw [combine,total]
  have r := local_nn c
  positivity

end Dipolar.ThermalInput
