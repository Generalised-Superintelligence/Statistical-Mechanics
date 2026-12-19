module

public import Lattice.ColdLimit
public import Lattice.ColdConstant
public import Lattice.ColdVariance

/-!
# The area coefficient of lattice Rényi entropy at zero temperature
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical Pointwise
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.Directions (width)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.Atoms (region vec)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal Lattice.Symbol
open Lattice.ShiftTrace (mean)
open Lattice.ColdComparison (model)
namespace Lattice.ColdEntropy

variable {d : Type*} [Fintype d] [Nonempty d] {D Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ}
variable {S : Finset (Patch (region D))} {T : Finset (Patch (region Γ))}
variable (A : Partition S) (G : Partition T)
variable (op : IsOpen D) (bnd : Bornology.IsBounded D) (sm : Smooth (region D))
    (h : Momentum.Interior b Γ r) (p : 0 < r)
    (opΓ : IsOpen Γ) (bd : Bornology.IsBounded Γ) (smΓ : Smooth (region Γ))
    {α : ℝ} (ha : 0 < α)

/-- The number variance sees every torus return. The remaining constant
is the one-dimensional excess integrated against the two normal measures.
Momentum coordinates here have period one. -/
def prediction (b : d → ℝ) (α L : ℝ) :=
  weight α * ColdVariance.prediction A G b L + ColdConstant.prediction A G α

def statistic (b : d → ℝ) (m : MeasurableSet Γ) (α : ℝ) :=
  SiteTrace.trace (sea (Wrapped.measurable b m)) (entropy α)

omit [Nonempty d] in
theorem coefficients (b : d → ℝ) (α L : ℝ) :
    prediction A G b α L =
      weight α * ((1/Real.pi^2) * Continuum.CauchyPair.slope
        (ColdVariance.halfArea A) (ColdVariance.halfArea G) * Real.log L +
          VarianceArea.coefficient D (Wrapped.block b Γ) (ColdVariance.halfArea A)
            (TubeSea.angularNormals (ColdVariance.halfArea G))) +
        ColdConstant.intervalFactor α * Continuum.CauchyPair.slope
          (ColdVariance.halfArea A) (ColdVariance.halfArea G) := by
  rw [prediction,ColdVariance.prediction_cycles]
  rfl

include op sm h p bd smΓ ha

/-- Smooth bounded open windows, a smooth occupied set inside the cell,
any positive Rényi order. Both graph partitions are arbitrary. -/
theorem two_terms :
    Tendsto (fun L : ℝ => areaInv d L * mean (statistic b opΓ.measurableSet α) (sites bnd L) -
        prediction A G b α L) atTop (𝓝 0) := by
  have u := ColdLimit.reduced p h opΓ.measurableSet bd op bnd sm ha
  have v := ColdConstant.limit opΓ.measurableSet bd op bnd A G sm smΓ ha
  have w := ColdVariance.mean_limit A G op bnd sm h p opΓ bd smΓ
  have k := (u.add (v.sub_const (ColdConstant.prediction A G α))).add (w.const_mul (weight α))
  rw [sub_self,mul_zero,add_zero,add_zero] at k
  apply k.congr
  intro L
  simp only [ColdBasis.delta,statistic,prediction]
  ring

#print axioms two_terms

end Lattice.ColdEntropy
