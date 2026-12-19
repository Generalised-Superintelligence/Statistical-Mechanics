module

public import Lattice.FlowMarker
public import Lattice.FlowResponse
public import Lattice.CropRemainder

/-!
# Entropy from a separated logarithmic response and a spatial rank bound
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
namespace Lattice.FlowMixed

universe v
variable {d : Type v} [Fintype d] {a : UnitAddTorus d → ℝ}
    {X Y Z S : Finset (Grid d)} {α q k m A M η K V r c B b : ℝ}

def toll (ha : Occupation a) (S : Finset (Grid d)) (q B : ℝ) :=
  Cost (Continuum.PhaseDefect.comm (FlowMarker.sign S) (LatticeFourier.op ha)) q B

theorem mixed_trace (crit : Criterion.{v} α q k m A M η K V) (ha : Occupation a)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (sx : X ⊆ S) (sy : Disjoint Y S) (p : 1 ≤ r)
    (rank : toll ha S q B)
    (budget : |c| * (2*(2^q*B)) + |b| * (2+q⁻¹) ≤ M*Real.log (2+r))
    (control : Controls (interaction ha X Y Z) b c r k m A) :
    |c*interaction ha X Y Z (entropy α)-b*weight α| ≤ K*r^(-η) := by
  have f := FlowSpatial.represents ha (X ∪ Y ∪ Z)
  have g := FlowSpatial.represents ha Z
  have j := FlowSpatial.represents ha (X ∪ Z)
  have l := FlowSpatial.represents ha (Y ∪ Z)
  have h := Finset.disjoint_union_left.mpr ⟨xz,yz⟩
  rw [FlowMarker.union h,FlowMarker.union xy] at f
  rw [FlowMarker.union xz] at j
  rw [FlowMarker.union yz] at l
  exact (Continuum.MixedReduction.mixed crit p (FlowMarker.separates sx sy Z)
    (FlowMarker.norm_add xz) (FlowMarker.norm_add yz) f g j l rank budget control).1

theorem mixed_residue (crit : Criterion.{v} α q k (m+2) A M η K V) (ha : Occupation a)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (sx : X ⊆ S) (sy : Disjoint Y S) (p : 1 ≤ r) (nn : 0 ≤ A)
    (rank : toll ha S q B)
    (budget : |c| * (2*(2^q*B)) +
      |c * mixed (Surface.excess a) X Y Z| * (2+q⁻¹) ≤ M*Real.log (2+r))
    (flat : Flat ha X Y Z c r k m A) :
    |c*mixed (fun U => SiteTrace.excess ha (entropy α) U -
      weight α*Surface.excess a U) X Y Z| ≤ K*r^(-η) := by
  have h := mixed_trace crit ha xy xz yz sx sy p rank budget
    (FlowResponse.controls ha xy xz yz p nn flat)
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  have t : mixed (SiteTrace.excess ha (entropy α)) X Y Z =
      interaction ha X Y Z (entropy α) := FlowVariance.bulk _ _ xy xz yz
  rw [← t]
  unfold mixed
  ring

#print axioms mixed_residue

end Lattice.FlowMixed
