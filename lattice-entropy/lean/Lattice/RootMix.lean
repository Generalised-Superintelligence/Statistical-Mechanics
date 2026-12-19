module

public import Lattice.RootSelect
public import Lattice.SamplingFloor

/-!
# Finite measures on the active roots of a sampled cut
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
namespace Lattice.RootMix

variable {d : Type*} [Fintype d] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {D : Set (d → ℝ)} {bnd : Bornology.IsBounded D}

structure Frame (bnd : Bornology.IsBounded D) (X : Type*) where
  L : ℝ
  large : 1 ≤ L
  θ : d → ℝ
  cell : θ ∈ unitCell
  V : Finset (d → ℤ)
  exactV : ∀ m, m ∈ V ↔ ActiveTube.unstable (L • D) m
  mark : (d → ℤ) → X

def ref (D : Set (d → ℝ)) (L : ℝ) (m : d → ℤ) (u : d → ℝ) : Pattern d :=
  encode {h | latticeCast (m+h) + u ∈ L • D}

theorem ref_meas (op : IsOpen D) {L : ℝ} (l : 0 < L) (m : d → ℤ) :
    Measurable (ref D L m) := by
  apply encode_meas
  intro i
  exact ((op.smul₀ l.ne').preimage (continuous_const.add continuous_id)).measurableSet

theorem ref_on (b : Bornology.IsBounded D) (L : ℝ) (m : d → ℤ)
    {u : d → ℝ} (hu : u ∈ unitCell) :
    ref D L m u = encode (view m (sites b L u)) := by
  unfold ref
  congr 1
  ext h
  exact (sampled b L u hu (m+h)).symm

def law (d : Type*) [Fintype d] := volume.restrict (unitCell : Set (d → ℝ))

instance prob (d : Type*) [Fintype d] : IsProbabilityMeasure (law d) :=
  ⟨by rw [law,Measure.restrict_apply_univ,unitCell_volume]⟩

variable (b : Frame bnd X)

def atom (m : d → ℤ) (u : d → ℝ) : State X d :=
  (b.mark m,encode (view m (sites bnd b.L b.θ)),ref D b.L m u,encode (view m b.V))

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem atom_meas (op : IsOpen D) (m : d → ℤ) : Measurable (atom b m) :=
  measurable_const.prodMk (measurable_const.prodMk
    ((ref_meas op (zero_lt_one.trans_le b.large) m).prodMk measurable_const))

def mix : FiniteMeasure (State X d) :=
  ⟨ENNReal.ofReal (areaInv d b.L) •
    ∑ m ∈ b.V, (law d).map (atom b m),by
      constructor
      rw [smul_apply,smul_eq_mul,sum_apply]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr
        fun m _ => measure_lt_top _ _)⟩

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem apply_set (op : IsOpen D) {s : Set (State X d)} (ms : MeasurableSet s) :
    (mix b : Measure (State X d)) s =
      ENNReal.ofReal (areaInv d b.L) * ∑ m ∈ b.V, law d (atom b m ⁻¹' s) := by
  simp only [mix,FiniteMeasure.toMeasure_mk,smul_apply,smul_eq_mul,sum_apply,
    Measure.map_apply (atom_meas b op _) ms]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem mass (op : IsOpen D) : ((mix b).mass : ℝ) = areaInv d b.L * b.V.card := by
  have n := ShiftTrace.area_nonnegative (d := d) b.large
  have a := apply_set b op MeasurableSet.univ
  simp only [preimage_univ,measure_univ,Finset.sum_const,nsmul_eq_mul,mul_one] at a
  rw [← FiniteMeasure.ennreal_mass] at a
  have h := congrArg ENNReal.toReal a
  simpa only [ENNReal.coe_toReal,ENNReal.toReal_natCast,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal n] using h

theorem integrate (op : IsOpen D) {f : State X d → ℝ} (c : Continuous f) :
    (∫ z, f z ∂(mix b : Measure (State X d))) =
      areaInv d b.L * ∫ u, ∑ m ∈ b.V, f (atom b m u) ∂law d := by
  have h (m) (_ : m ∈ b.V) : Integrable f ((law d).map (atom b m)) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i (m) (hm : m ∈ b.V) : Integrable (fun u => f (atom b m u)) (law d) :=
    (h m hm).comp_measurable (atom_meas b op m)
  simp only [mix,FiniteMeasure.toMeasure_mk,integral_smul_measure,ENNReal.toReal_ofReal
    (ShiftTrace.area_nonnegative (d:=d) b.large),smul_eq_mul]
  rw [integral_finsetSum_measure h,integral_finsetSum b.V i]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun m hm =>
    integral_map (atom_meas b op m).aemeasurable (h m hm).aestronglyMeasurable)

#print axioms integrate

end Lattice.RootMix
