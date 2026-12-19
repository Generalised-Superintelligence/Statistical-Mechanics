module

public import Lattice.TangentPath
public import Lattice.TangentWidth
public import Lattice.RootIntegral
public import Lattice.PatternMeasureCore
public import Lattice.ColdVariance

/-!
# The averaged reversal count is bounded by a difference of continuum losses
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
open Lattice.RootBorel Lattice.RootBits
open scoped Pointwise
open Lattice.RootSelect Lattice.Crystal Lattice.ConvexSample Lattice.Rescale
open Lattice.ShiftTrace (cell_measurable sites_integrable cell_const)
open Lattice.RootMix
open Lattice.RootAverage
open Lattice.RootLimit
attribute [local instance] Lattice.RootLimit.state_borel
open Lattice.PlaneLimit Lattice.Atoms
open Lattice.RootNormal
open Lattice.RootPlane
open Lattice.RootMark
open Lattice.RootSide
open Lattice.RootProfile
open Lattice.RootTypical
open Lattice.RootIdentity
open Lattice.RootLayer
open Lattice.Sampling (volumeLoss)
open Lattice.TangentPath (turn)
open Lattice.TangentWidth (NoTie)
open Continuum.Directions (Sphere width)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.ColdVariance (halfArea)
open scoped RealInnerProductSpace
namespace Lattice.TangentAverage

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}
variable {a : ℕ → Frame bnd X} {ν : FiniteMeasure (State X d)} {C : ℝ}
variable {p : X → d → ℝ}
variable {U : Finset (Patch (region D))}

def reversal (i j : d → ℤ) (z : State X d) :=
  turn (0 ∈ bits z.2.2.1) (i ∈ bits z.2.2.1) (i+j ∈ bits z.2.2.1)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Fintype d] in
theorem continuous (i j : d → ℤ) : Continuous (reversal (X := X) i j) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_nhds_of_eventually_eq ?_
  have s := RootBits.read (P := fun z : State X d => z.2.2.1) (by fun_prop) x
  filter_upwards [s 0,s i,s (i+j)] with y h k w
  simp only [reversal,bit,h,k,w]

omit [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X] in
theorem sum (b : Frame bnd X) (i j : d → ℤ) {u : d → ℝ} (hu : u ∈ unitCell) :
    ∑ m ∈ b.V, reversal i j (atom b m u) ≤
      (crossings (sites bnd b.L u) i : ℝ) + crossings (sites bnd b.L u) j -
      crossings (sites bnd b.L u) (i+j) := by
  simp only [reversal,atom,ref_on bnd b.L _ hu,decode,view,mem_ofPred_eq,add_zero]
  exact TangentPath.bound _ _ _ _

theorem bound (b : Frame bnd X) (op : IsOpen D) (i j : d → ℤ) :
    (∫ z, reversal i j z ∂(mix b : Measure (State X d))) ≤
      areaInv d b.L * volumeLoss (b.L • D) i +
      areaInv d b.L * volumeLoss (b.L • D) j -
      areaInv d b.L * volumeLoss (b.L • D) (i+j) := by
  let t := fun u => ∑ m ∈ b.V, reversal i j (atom b m u)
  have it : Integrable t (law d) := by
    refine integrable_finsetSum _ ?_
    intro m _
    exact ((continuous (X := X) i j).integrable_of_hasCompactSupport
      (μ := (law d).map (atom b m)) (HasCompactSupport.of_compactSpace _)).comp_measurable
        (atom_meas b op m)
  let e (v : d → ℤ) (u : d → ℝ) := (crossings (sites bnd b.L u) v : ℝ)
  have p := zero_lt_one.trans_le b.large
  have ie (v) : Integrable (e v) (law d) := sites_integrable op bnd p (fun S => (crossings S v:ℝ))
  have eq (v) : ∫ u, e v u ∂law d = volumeLoss (b.L • D) v :=
    PatternMeasure.mean_crossings op bnd p v
  have le : t ≤ᵐ[law d] fun u => e i u + e j u - e (i+j) u := by
    filter_upwards [ae_restrict_mem cell_measurable] with u hu
    exact sum b i j hu
  have h := integral_mono_ae it
    (show Integrable (fun u => e i u + e j u - e (i+j) u) (law d) from
      ((ie i).add (ie j)).sub (ie _)) le
  rw [integral_sub (f := fun u => e i u + e j u) ((ie i).add (ie j)) (ie _),
    integral_add (ie i) (ie j),eq,eq,eq] at h
  rw [integrate b op (continuous _ _),← mul_add,← mul_sub]
  exact mul_le_mul_of_nonneg_left h (ShiftTrace.area_nonnegative b.large)

theorem mean (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (sm : Smooth (region D)) {L : ℕ → ℝ} (grows : Tendsto L atTop atTop)
    (v : d → ℤ) :
    Tendsto (fun n => areaInv d (L n) * volumeLoss (L n • D) v) atTop
      (𝓝 (width (halfArea A) (vec v))) := by
  obtain ⟨K,m⟩ := ColdVariance.chosen_model A op bd sm
  have b (x : EuclideanSpace ℝ d) :
      |Continuum.Dilation.loss volume (region D) x - width (halfArea A) x| ≤ K*‖x‖^2 := by
    have fin : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bd.measure_lt_top
    have z := m.residue x
    rwa [Continuum.SpectralBody.deficit_eq (Atoms.opened op).measurableSet fin] at z
  simpa using TubeCounting.continuum_ray D op (halfArea A) K b grows v 1 zero_lt_one

theorem limit (A : Partition U) (sm : Smooth (region D)) (h : Limit a p ν C)
    (i j : d → ℤ) :
    (∫ z, reversal i j z ∂(ν : Measure (State X d))) ≤
      TangentWidth.excess (halfArea A) (vec i) (vec j) := by
  have m := mean A h.op bnd sm h.grows
  have e : vec (i+j) = vec i + vec j := by simp [vec,WithLp.toLp_add]
  apply le_of_tendsto_of_tendsto (RootCompact.weak h.weak (continuous i j))
    (by simpa only [TangentWidth.excess,e] using ((m i).add (m j)).sub (m (i+j)))
  exact Eventually.of_forall fun n => bound _ h.op _ _

#print axioms limit

end Lattice.TangentAverage
