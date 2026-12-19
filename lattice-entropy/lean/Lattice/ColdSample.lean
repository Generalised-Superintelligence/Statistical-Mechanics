module

public import Lattice.ColdEntropy
public import Lattice.EntropyAbsolute

/-!
# Displacement tests for the entropy of a fixed projection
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
open Lattice.SamplingFloor (error)
open Lattice.ColdVariance (halfArea)
namespace Lattice.ColdSample

variable {d : Type*} [Fintype d] {E : Set (UnitAddTorus d)} {D : Set (d → ℝ)}
variable (op : IsOpen D) (bnd : Bornology.IsBounded D) (sm : Smooth (region D))
variable (m : MeasurableSet E) {α : ℝ} (ha : 0 < α)

theorem realize (m : MeasurableSet E) :
    ∃ e : UnitAddTorus d → ℝ, Measurable e ∧ volume {x | e x = 0} = 0 ∧
      Cooling.seaSet e 0 = E := by
  let e := fun x => if x ∈ E then (-1:ℝ) else 1
  refine ⟨e,Measurable.ite m measurable_const measurable_const,?_,?_⟩
  · have z : {x | e x = 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq,notMem_empty,iff_false,e]
      split_ifs <;> norm_num
    rw [z,measure_empty]
  ext x
  by_cases h : x ∈ E <;> simp [Cooling.seaSet,e,h]

theorem observable {e : UnitAddTorus d → ℝ} (me : Measurable e) (ha : 0 < α) :
    EntropySampling.Observable (Cooling.valid me 0 0) ha
      (SiteTrace.trace (sea (Cooling.sea_meas me 0)) (entropy α)) := by
  have f (a : UnitAddTorus d → ℝ) (g : Occupation a)
      (u : a = filled (Cooling.seaSet e 0)) :
      EntropySampling.Observable g ha
        (SiteTrace.trace (sea (Cooling.sea_meas me 0)) (entropy α)) := by
    subst a
    left
    exact (SamplingCooling.sea_excess_eq_trace (Cooling.sea_meas me 0)
      (TraceLimit.entropy_zeroBoundary ha)).symm
  exact f _ _ (by simp [Cooling.occupation])

variable {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)

include op bnd sm ha large size

theorem absolute (P : ℕ → ℝ) :
    Tendsto (fun n => ∫ t in unitCell,
      |areaInv d (L n)*SiteTrace.trace (sea m) (entropy α) (sites bnd (L n) t) - P n|)
      atTop (𝓝 0) ↔
    Tendsto (fun n => areaInv d (L n) * mean (SiteTrace.trace (sea m) (entropy α))
      (sites bnd (L n)) - P n) atTop (𝓝 0) := by
  obtain ⟨e,me,z,rfl⟩ := realize m
  exact EntropyAbsolute.target_iff D op bnd sm large size me z (T:=fun _ => 0)
    (fun _ => le_rfl) tendsto_const_nhds ha (fun _ => observable me ha) P

variable {S : Finset (Patch (region D))}

omit ha large size in
theorem projected (A : Partition S) :
    ∃ K, ∀ x : EuclideanSpace ℝ d,
      |Continuum.Dilation.loss volume (region D) x - width (halfArea A) x| ≤ K * ‖x‖ ^ 2 := by
  let W : Continuum.Band.Window (EuclideanSpace ℝ d) :=
    ⟨region D,(Atoms.opened op).measurableSet,Atoms.bounded bnd⟩
  obtain ⟨_,hK⟩ := Continuum.TubeVariation.smooth (D := W) sm
  obtain ⟨M,_,B⟩ := Continuum.ProjectedArea.quadratic (D := W) A hK
  exact ⟨M,B⟩

variable [Nonempty d]
include ht

theorem criterion (A : Partition S) :
    Tendsto (fun n => error (SiteTrace.trace (sea m) (entropy α)) bnd (L n) (θ n))
      atTop (𝓝 0) ↔
    ∀ h, coeff (filled E) h ≠ 0 →
      Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h : ℝ))
        atTop (𝓝 (width (halfArea A) (vec h))) := by
  obtain ⟨e,me,z,rfl⟩ := realize m
  obtain ⟨K,u⟩ := projected op bnd sm A
  exact EntropySampling.criterion_of_width D op bnd sm large size ht me z
    (T:=fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds ha
    (fun _ => observable me ha) (halfArea A) K u

#print axioms absolute
#print axioms criterion

theorem lower (A : Partition S) (F : (d → ℤ) → ℝ)
    (count : ∀ h, Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h : ℝ))
      atTop (𝓝 (width (halfArea A) (vec h) + F h)))
    {R : ℝ} (lim : Tendsto
      (fun n => error (SiteTrace.trace (sea m) (entropy α)) bnd (L n) (θ n)) atTop (𝓝 R)) :
    (∀ h, 0 ≤ F h) ∧ Summable (fun h => Sampling.weight (coeff (filled E)) h * F h) ∧
     (∑' h, Sampling.weight (coeff (filled E)) h * F h) ≤ R := by
  obtain ⟨e,me,z,rfl⟩ := realize m
  obtain ⟨K,u⟩ := projected op bnd sm A
  obtain ⟨s,t,_,l⟩ := EntropySampling.extra_cost D op bnd sm large size ht me z
    (T:=fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds ha
    (fun _ => observable me ha) (halfArea A) K u F count lim
  exact ⟨s,t,l⟩

#print axioms lower

end Lattice.ColdSample
