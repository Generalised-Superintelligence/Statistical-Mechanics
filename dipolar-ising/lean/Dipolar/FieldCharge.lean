module

public import Dipolar.OrdinarySpectrum
public import Thermal.CountedLevels

/-!
# A local energy estimate with arbitrary admissible fields

The tail sees only defects of the smaller detection window.
Bounding this cost by a fraction of the physical excess works
also when a contour has a nonempty, decorated interior.
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.BoundaryBudget
open Dipolar.CellLabels Dipolar.OuterTile Dipolar.CellScore Dipolar.CellTest
open Dipolar.StripStep Dipolar.TunedStrip Dipolar.ShapeRecord
open Thermal Thermal.FillingCode Thermal.SecantRoot Thermal.FirstLevel
open scoped Classical
open Dipolar.CellInsertion
namespace Dipolar.FieldCharge

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable [Fintype A] {E : Input M W Ω} {z : ℕ → ℝ} {w α x y δ : ℝ} {m : ℕ}
variable {q : Λ} {D : Finset Site}

def bound (E : Input M W Ω) (q : Λ) (x : ℝ) :=
  ∀ D : Finset Site, ∀ g : Cargo M q D, ∀ f, StaticField.allowed E.m E.v E.r (box g) f →
    score (E.P 0) q g.x (box g) f ≤ x

open Dipolar.GibbsStability Dipolar.SpinCutoff Dipolar.ThermalInput
open Dipolar.LabelSlope Dipolar.CellHamiltonian Dipolar.SpinWindow
open Dipolar.HeatKernels Dipolar.ThermalDisplacement

variable {O : OrbitPair} {β X θ : ℝ} {c : O.Setup}

def floor (c : O.Setup) (q : O.Label) (X : ℝ) :=
  ∀ D : Finset Site, ∀ g : Cargo (cells c) q D, X ≤ energy c g

theorem protect (b : 0 < β) {q : O.Label} (a : floor c q X)
    (k : mass (slow c + fast c) ≤ θ*c.κ) (n : 0 ≤ θ) (l : θ ≤ 1) :
    bound (tables c b.le) q (-(β*((1-θ)*X))) := by
  intro D g f j
  let u := view g.x
  have r : CellLabels.base (cells c) (lift c.d u) q (box g) := by
    rw [show lift c.d u = g.x from recover g.valid.1]
    exact g.valid.2.1
  have p := c.defect q.val q.2 (box g) u (SpinTable.exterior r)
  rw [← WindowCost.exact_core c.data.closed c.large r c.le,Set.ncard_coe_finset] at p
  change _ ≤ energy c g at p
  have y := WindowCost.field (fields c b.le 0) (localized c β 0) j u
  rw [combine,total,show lift c.d u = g.x from recover g.valid.1] at y
  change score (weights c β 0) q g.x (box g) f ≤ _
  rw [field_eq]
  have d := price_at_tie b g
  change score (weights c β 0) q g.x (box g) 0 = _ at d
  rw [d]
  linarith only [y,mul_le_mul_of_nonneg_left p (mul_nonneg b.le n),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k b.le)
      (Nat.cast_nonneg (α := ℝ) (WindowCost.core O.family c.k u (box g)).card),
    mul_le_mul_of_nonneg_left (a D g) (mul_nonneg b.le (sub_nonneg.mpr l))]

theorem half (b : 0 < β) {q : O.Label} (a : floor c q X) :
    bound (tables c b.le) q (-(β*(X/2))) := by
  have g : mass (slow c + fast c) < c.κ/2 := c.tail
  simpa only [show (1-1/2:ℝ)*X = X/2 by ring] using
    protect b a (θ := 1/2) (by linarith only [g]) (by norm_num) (by norm_num)

end Dipolar.FieldCharge
