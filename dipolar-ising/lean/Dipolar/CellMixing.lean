module

public import Dipolar.SpatialSuppression
public import Dipolar.CellTest

/-!
# Spatial estimates at the limiting exchange

Every positive cutoff at the limit lies in the comparison strip
for the preceding cutoff. The matrices used below are independent
of the cutoff, of the phase and of the finite catalogue.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.OuterTile Dipolar.StripStep
open Dipolar.TunedStrip Dipolar.CellTest Dipolar.SpatialSuppression
open Dipolar.FenceRange Dipolar.BoundaryBudget
open Thermal Thermal.SecantRoot Thermal.SpatialCharge
open scoped Classical
namespace Dipolar.CellMixing

variable {A Λ W Ω : Type} [Zero W] {M : CellLabels.System A Λ}
variable [Fintype A] {E : CellTest.Input M W Ω} {z : ℕ → ℝ} {w : ℝ}
variable (b : Estimates E) (r : Roots (data E) z w)

def tight (E : CellTest.Input M W Ω) :=
  SpatialSuppression.small E.v E.r (ShapeRecord.rate A) E.τ

def catalog (E : CellTest.Input M W Ω) (w : ℝ) (n : ℕ) (q : Λ) (R : Finset Site) :=
  SpatialCharge.Input (CellGas.model (E.P w) q R n)
    (StaticField.valid E.m E.v E.r (CellGas.model (E.P w) q R n) (CellGas.mark (E.P w)))
    (reachMatrix (ShapeRecord.rate A) E.τ) (field E.v E.r)

include b in
theorem resolves : tight E := by
  have v := together (E.fields 0).main (CellChannels.short (E.fields 0))
  have k : 0 ≤ ShapeRecord.rate A := by unfold ShapeRecord.rate; positivity
  have s : FillingCode.ratio (ShapeRecord.rate A) E.τ < 1 := b.small
  have e : (2+3*mass (E.v+E.r)) * FillingCode.budget (ShapeRecord.rate A) E.τ ≤ 1 := b.room
  exact ⟨FenceRange.bound k s,⟨fun i j => v.nn _,column v,row v⟩,
    FillingCode.nonnegative k s,BoundaryBudget.positive v,
    by linarith only [e,FillingCode.nonnegative k s]⟩

include b r in
theorem realize (q : Λ) (Q : Finset Site) (n : ℕ) :
    ∃ R : Finset Site, Q ⊆ R ∧ catalog E w (n+1) q R := by
  obtain ⟨a,y,h⟩ := r.balance n
  have p := TunedStrip.bound b.rates r n
  have u := (TunedStrip.inside b.rates r n).2
  have v := (CellTest.tests b n _ _ y h p).near w u
  obtain ⟨R,i,Y,s⟩ := b.field w (n+1) q Q
  have charge := BareCharge.charge E.linear h p u (b.bare q R (n+1))
  have d : 0 ≤ E.G := zero_le_one.trans E.linear.nn
  have k : E.G*radius n*((n+1:ℕ):ℝ) ≤ E.G := by
    rw [mul_assoc,radius,div_mul_cancel₀ _ (by positivity),mul_one]
  have l : |w| ≤ 2 := (r.small.trans b.rates.small).trans (by norm_num)
  let t := E.fields w
  obtain ⟨read,j⟩ := E.binary
  let B : MarkPressure.Bounds (CellGas.model (E.P w) q R (n+1)) (CellGas.mark (E.P w))
      E.m E.v E.r Q Y E.j ShapeRecord.record ShapeRecord.index
      (ShapeRecord.rate A) (data E).L E.τ :=
    ⟨CellGas.system _ _ _ t,CellGas.nearby _ _ _ _,ShapeRecord.layout j _ _ _ _,b.tau,b.cost,
     CellGas.bound t (CellShift.cost_bound E.linear b.scale l q),s,b.small,b.room,
     EraseContour.suppression (CellGas.system _ _ _ t) y v
       (CellPeel.surgery E.d t (mul_nonneg d (SecantRoot.positive n).le) k charge) b.rates.cost d⟩
  refine ⟨R,i,SpatialSuppression.input B ?_⟩
  intro g j x a c
  exact reach (joins g) x c (ShapeRecord.length g)

end Dipolar.CellMixing
