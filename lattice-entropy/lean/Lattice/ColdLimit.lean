module

public import Lattice.ColdPassage
public import Lattice.ColdTightContexts

/-!
# No higher-cumulant cost for the sharp occupation at the area scale
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier Lattice.Symbol
open Lattice.ConvexSample (sites)
open Lattice.ColdTight (Op)
open Lattice.Atoms (region)
open Lattice.ColdSpectral (TraceClass word_finite)
open Lattice.ColdTelescope Lattice.ColdBridge
open Continuum.BlockRotation Lattice.ColdCumulant
open Lattice.ColdBound
open Lattice.ColdComparison (model)
open Lattice.ColdBasis (delta)
open Continuum.CutTrace (Represents)
open Continuum.OrthogonalJoin (embed)
open Lattice.ColdPassage (test)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
namespace Lattice.ColdLimit

variable {ι d : Type*} [Fintype d] [Fintype ι] {D Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ}
variable (p : 0 < r) (h : Momentum.Interior b Γ r) (m : MeasurableSet Γ)
    (bd : Bornology.IsBounded Γ) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (sm : Continuum.GraphWindow.Smooth (region D))

include h in
theorem accurate (i : 0 < Fintype.card ι) (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ j in atTop, Accurate ι b p m j ε := by
  unfold Accurate
  apply (eventually_all_finset _).mpr
  intro l hl
  have a (k : ℕ) (u : k ∈ blocks l) :=
    factor_tight p h m k ((partition_blocks hl i).2 _ u)
  exact ColdTight.cyclic_context_replacement _ (ColdLocal.tight b p)
    (smoothFactor b p m) (sharp b m 1) (blocks l) (fun k u => (a k u).1)
    (fun k u => (a k u).2) ε e

theorem eval_eq (I : Type*) [Fintype I] [e : DecidableEq I] :
    test I = (ColdPolynomial.cumulant (Finset.univ : Finset I)).eval := by
  let f := fun (de : DecidableEq I) =>
    (@ColdPolynomial.cumulant I de (Finset.univ : Finset I)).eval
  exact congrArg f (Subsingleton.elim (Classical.typeDecidableEq I) e)

include p h sm

theorem higher_cumulants (i : 3 ≤ Fintype.card ι) :
    Tendsto (delta bnd (Wrapped.measurable b m) (model m bd op bnd) (test ι))
      atTop (𝓝 0) :=
  ColdPassage.limit_of_accurate p h m bd op bnd sm i
    (fun ε e => (accurate p h m (show 0 < Fintype.card ι by omega) ε e).exists)

/-- After subtracting the variance multiple, the averaged lattice and
continuum traces agree through order L^(d-1). No regularity of the
occupation set beyond measurability and a margin in the cell is needed. -/
theorem reduced {α : ℝ} (ha : 0 < α) :
    Tendsto (fun L : ℝ => delta bnd (Wrapped.measurable b m) (model m bd op bnd)
      (entropy α) L - weight α * delta bnd (Wrapped.measurable b m) (model m bd op bnd)
        LayerTransfer.variance L) atTop (𝓝 0) := by
  exact ColdBasis.entropy_reduced_limit (H:=Torus d) op bnd (Wrapped.measurable b m)
    (model m bd op bnd) (ColdComparison.control p h m bd op bnd sm)
    (fun n => by
      have w := higher_cumulants p h m bd op bnd sm (ι:=Fin (n+3)) (by simp)
      rw [eval_eq (Fin (n+3))] at w
      exact w) ha

#print axioms higher_cumulants
#print axioms reduced

end Lattice.ColdLimit
