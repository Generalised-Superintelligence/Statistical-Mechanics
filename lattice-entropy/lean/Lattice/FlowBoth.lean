module

public import Lattice.FlowNormalization
public import Lattice.FlowExterior

/-!
# The same separated-strip estimate controls both entropies
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate
open Continuum.LogResolvent (ell)
open Continuum.CutTrace (Represents)
open Continuum.PencilBound (Effect)
open Continuum.LogPotential (potential)
open Continuum.SquareFTC (unit)
open Lattice.Symbol
open Lattice.FlowHessian Lattice.CropBox Lattice.FlowVariance
open Continuum.SquareAverage (avg)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (model attenuation)
open Continuum.MixedReduction (Controls Conclusion)
open Lattice.FlowSpatial (cut)
open Lattice.FlowResponse (interaction Flat)
open Continuum.RankBound (Cost)
open Continuum.MixedReduction (Criterion)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.FlowMixed (toll)
open Continuum.VarianceResolvent (variance)
open Lattice.OuterTrace (entropyM Exhausts)
open Lattice.FlowExterior (outside remainder)
namespace Lattice.FlowBoth

universe v
variable {d : Type v} [Fintype d] {a : UnitAddTorus d → ℝ}
    {X Y Z : Finset (Grid d)} {k m A : ℝ}

/-- The outer trace needs only one exhaustion. No inclusion relations
between successive members of the exhaustion are required. -/
def Both (ha : Occupation a) (X Y Z : Finset (Grid d)) (c r k m A : ℝ) : Prop :=
  Flat ha X Y Z c r k m A ∧
    ∃ U : ℕ → Finset (Grid d), Exhausts U ∧
      ∀ᶠ n in atTop, Flat ha X Y (outside X Y Z (U n)) c r k m A

theorem disjoint_outside (X Y Z U : Finset (Grid d)) :
    Disjoint X (outside X Y Z U) ∧ Disjoint Y (outside X Y Z U) := by
  constructor <;> refine Finset.disjoint_left.mpr fun i hi h => ?_
  · exact (Finset.mem_sdiff.mp h).2 (by simp [hi])
  · exact (Finset.mem_sdiff.mp h).2 (by simp [hi])

theorem transfer {α : ℝ} (hα : 0 < α) (hk : 0 < k) (hm : 0 ≤ m) (ha : 0 ≤ A) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ σ K : ℝ, 0 < σ ∧ 0 ≤ K ∧
      ∀ {d : Type v} [Fintype d] {a : UnitAddTorus d → ℝ} (occ : Occupation a)
      {X Y Z S : Finset (Grid d)} {r c W B : ℝ}, 1 ≤ r → 1 ≤ W →
      Disjoint X Y → Disjoint X Z → Disjoint Y Z → X ⊆ S → Disjoint Y S →
      toll occ S q B → |c| * B ≤ W*r^σ → Both occ X Y Z c r k m A →
      |c*mixed (remainder (SiteTrace.excess occ (entropy α)) a α) X Y Z| ≤ W*K/r^σ ∧
      |c*mixed (remainder (entropyM occ hα) a α) X Y Z| ≤ W*K/r^σ := by
  obtain ⟨q,hq,σ,K,hσ,hK,step⟩ := FlowNormalization.transfer.{v} hα hk hm ha
  refine ⟨q,hq,σ,K,hσ,hK,?_⟩
  intro d hd a occ X Y Z S r c W B hr hw xy xz yz sx sy rank cost flat
  obtain ⟨f,U,hU,g⟩ := flat
  have one := step occ hr hw xy xz yz sx sy rank cost f
  refine ⟨one,FlowExterior.bound occ hα xy xz yz hU ?_ ?_⟩
  · rwa [FlowExterior.trace_remainder occ α xy xz yz]
  · filter_upwards [g] with n hn
    obtain ⟨xx,yy⟩ := disjoint_outside X Y Z (U n)
    rw [FlowExterior.trace_remainder occ α xy xx yy]
    exact step occ hr hw xy xx yy sx sy rank cost hn

#print axioms transfer

end Lattice.FlowBoth
