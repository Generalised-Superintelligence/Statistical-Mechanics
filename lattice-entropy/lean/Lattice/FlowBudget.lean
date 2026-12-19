module

public import Lattice.FlowMixed

/-!
# Variance control from the same rank estimate as entropy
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
open Continuum.VarianceResolvent (variance)
open Continuum.ShiftIntegral (coefficient)
open Continuum.LogResolvent (mass)
open Continuum.RankShift (signal difference)
open Continuum.PhaseSwitch (Marker)
open Continuum.PhaseDefect (comm)
open Continuum.OrthogonalJoin (embed)
open Continuum.MixedReduction (Functional)
namespace Lattice.FlowBudget

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L N : H →L[ℂ] H} {F G : Functional} {q B c : ℝ}

theorem variance_bound (p : q ∈ Ioo (0:ℝ) 1) (r : Represents L F) (s : Represents N G)
    (cost : Cost (L-N) q B) :
    |c*(F-G) variance| ≤ |c| * (2*B) := by
  obtain ⟨l,hl,f⟩ := r
  obtain ⟨n,hn,g⟩ := s
  obtain ⟨ι,w,x,y,h,u,b⟩ := cost
  have t := Continuum.RankShift.tails l n c h p.1 p.2.le u
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg c))
  have eq := (Continuum.RankShift.formula l n c hl hn Continuum.TraceTests.variance
    (Continuum.VarianceResolvent.finite (Continuum.RankShift.ordinary l hl))
    (Continuum.VarianceResolvent.finite (Continuum.RankShift.ordinary n hn))).2
  rw [Continuum.RankShift.difference,f _ Continuum.CutTrace.fluctuation,g _ Continuum.CutTrace.fluctuation] at eq
  change |c*(F variance-G variance)| ≤ _
  rw [← Real.norm_eq_abs,← Complex.norm_real,← eq,coefficient]
  refine le_trans (norm_integral_le_of_norm_le t.integrable.norm ?_) (mass t)
  filter_upwards [t.supported] with z hz
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Continuum.VarianceResolvent.derivative]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [abs_le]
  constructor <;> linarith [hz.1,hz.2]

theorem marker_bound {U P X Y Z : H →L[ℂ] H} {J T : Functional}
    (p : q ∈ Ioo (0:ℝ) 1) (d : Marker U X Y Z) (x : ‖X+Z‖ ≤ 1) (y : ‖Y+Z‖ ≤ 1)
    (f : Represents (embed (X+Y+Z) P) F) (g : Represents (embed Z P) G)
    (j : Represents (embed (X+Z) P) J) (l : Represents (embed (Y+Z) P) T)
    (b : Cost (comm U P) q B) :
    |c*((F+G)-(J+T)) variance| ≤ |c| * (2*(2^q*B)) :=
  variance_bound p
    (Continuum.CutTrace.unitary (Continuum.Mixer.unit d.unit) (Continuum.CutTrace.join f g))
    (Continuum.CutTrace.join j l) (Continuum.PhaseSwitch.bound d P x y b)

variable {d : Type v} [Fintype d] {a : UnitAddTorus d → ℝ} {X Y Z S : Finset (Grid d)}

theorem amplitude (ha : Occupation a) (p : q ∈ Ioo (0:ℝ) 1)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (sx : X ⊆ S) (sy : Disjoint Y S) (rank : FlowMixed.toll ha S q B) :
    |c*mixed (Surface.excess a) X Y Z| ≤ |c| * (2*(2^q*B)) := by
  have f := FlowSpatial.represents ha (X ∪ Y ∪ Z)
  have g := FlowSpatial.represents ha Z
  have j := FlowSpatial.represents ha (X ∪ Z)
  have l := FlowSpatial.represents ha (Y ∪ Z)
  have h := Finset.disjoint_union_left.mpr ⟨xz,yz⟩
  rw [FlowMarker.union h,FlowMarker.union xy] at f
  rw [FlowMarker.union xz] at j
  rw [FlowMarker.union yz] at l
  have eq : Surface.excess a = SiteTrace.excess ha variance :=
    (funext (SiteTrace.excess_variance ha)).symm
  rw [eq]
  unfold SiteTrace.excess
  rw [FlowVariance.bulk _ _ xy xz yz]
  exact marker_bound p (FlowMarker.separates sx sy Z)
    (FlowMarker.norm_add xz) (FlowMarker.norm_add yz) f g j l rank

#print axioms amplitude

end Lattice.FlowBudget
