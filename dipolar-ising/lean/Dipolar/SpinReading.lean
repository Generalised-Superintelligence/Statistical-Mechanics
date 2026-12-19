module

public import Dipolar.CellExpectation
public import Dipolar.ThermalInput

/-!
# Reading a magnetization difference from the outermost bodies

For an object with exterior label q take (spin minus reference spin)/2.
This vanishes off the body, including at sites of the exterior fence.
Its cell average is the mark's scalar channel, pointwise.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.SpinWindow
open Dipolar.SpinCutoff Dipolar.LabelSlope Dipolar.CellHamiltonian
open Dipolar.GibbsEnergy Dipolar.SpinTable Dipolar.PeriodMark Dipolar.OuterTile
open Thermal.SquareSignal Thermal.HullGas
open scoped Classical
namespace Dipolar.SpinReading

variable {A : OrbitPair} {n : ℕ} {D Q : Finset Site} {q : A.Label}
variable {c : A.Setup}

def difference (q : A.Label) (i : Site) (x : Config) := (spin i x - spin i q.val) / 2

def test (q : A.Label) (i : Site) (x : State) := difference q i (config x)

def reading (i : Site) (g : Tile (cells c) q Q n) := difference q i (view g.x)

theorem basis (i : Site) (g : Tile (cells c) q Q n) (b : i ∉ OuterTile.box g) : reading i g = 0 := by
  have e := g.valid.2.1 i b
  change g.x i = lift c.d q.val i at e
  simp [reading,difference,spin,view,e,atZero,lift]

theorem local_test (β z : ℝ) : Thermal.HullTests.localTest (CellGas.model (weights c β z) q Q n)
    reading := by
  intro i g
  change |reading i g| ≤ if i ∈ OuterTile.box g then 1 else 0
  split
  · unfold reading difference spin
    split_ifs <;> norm_num
  · rw [basis i g ‹_›,abs_zero]

theorem total_read (L : Finset (Tile (cells c) q Q n)) (b : TileMap.fits L D) (i : Site) :
    test q i (CellTable.state (code c.large) L) = ∑ g ∈ L, reading i g := by
  let f (a : Cell c.d) := ((if atZero a then 1 else -1) - spin i q.val)/2
  have e : f ((cells c).pure q i) = 0 := by
    change f (lift c.d q.val i) = 0
    simp [f,atZero,lift,spin]
  change difference q i (config (state (view (TileMap.join L)))) = _
  rw [unpack]
  exact CellExpectation.collapse L b i f e

variable (c) (β z : ℝ)

theorem mean (d : D ⊆ Q) (q : A.Label) (n : ℕ) (i : Site) :
    avg (CellGas.model (weights c β z) q Q n) D 0 (reading i) =
      CellExpectation.average (SpinMotion.table (weights c β z) n q D) (test q i) :=
  CellExpectation.expectation _ _ d _ _ (fun L b => total_read L b i)

theorem point (i : Site) (g : Tile (cells c) q Q n) :
    StaticField.test Mark.scalar (CellGas.mark (weights c β z)) i g =
      (∑ a ∈ SpectralLaw.box c.n, reading (i+a) g) / TiledSquare.area c.n := by
  have e := SpinWindow.recover g.valid.1
  have v : g.x i = lift c.d (view g.x) i := (congrFun e i).symm
  have u := (neutral c _ q.2 i).1
  have w := (div_eq_zero_iff.mp u).resolve_right (TiledSquare.area_pos c.n).ne'
  change (PeriodMark.mark c.n i (g.x i)).scalar = _
  rw [v,actual (stencil_large c),value]
  simp only [reading,difference,← sum_div,sum_sub_distrib,w,sub_zero,FilteredPairs.mean,TiledSquare.area]
  ring

theorem average (q : A.Label) (Q D : Finset Site) (n : ℕ) (i : Site) :
    avg (CellGas.model (weights c β z) q Q n) D 0
      (StaticField.test Mark.scalar (CellGas.mark (weights c β z)) i) =
      (∑ a ∈ SpectralLaw.box c.n, avg (CellGas.model (weights c β z) q Q n) D 0
        (reading (i+a))) / TiledSquare.area c.n := by
  unfold avg Thermal.HullGas.expect total
  simp only [point c β z,← sum_div,← mul_div_assoc]
  congr 1
  rw [sum_comm (s := SpectralLaw.box c.n)]
  refine sum_congr rfl fun L _ => ?_
  rw [← mul_sum,sum_comm]

end Dipolar.SpinReading
