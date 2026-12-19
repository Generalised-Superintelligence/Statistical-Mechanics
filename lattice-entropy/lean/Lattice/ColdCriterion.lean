module

public import Lattice.ColdSample

/-!
# The area term, a criterion for individual samples and the cost of excess exits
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
open Lattice.ColdEntropy
open Lattice.ColdVariance (halfArea)
namespace Lattice.ColdCriterion

variable {d : Type*} [Fintype d] [Nonempty d] {D Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ}
variable {S : Finset (Patch (region D))} {T : Finset (Patch (region Γ))}
variable (A : Partition S) (G : Partition T)
variable (op : IsOpen D) (bnd : Bornology.IsBounded D) (sm : Smooth (region D))
    (h : Momentum.Interior b Γ r) (p : 0 < r)
    (opΓ : IsOpen Γ) (bd : Bornology.IsBounded Γ) (smΓ : Smooth (region Γ))
    {α : ℝ} (ha : 0 < α)
variable {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
variable {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)

include op sm h p bd smΓ ha large size

/-- Mean absolute error tends to zero, which also controls the proportion
of shifts outside any fixed tolerance. -/
theorem absolute :
    Tendsto (fun n => ∫ t in unitCell,
      |areaInv d (L n) * statistic b opΓ.measurableSet α (sites bnd (L n) t) -
        prediction A G b α (L n)|) atTop (𝓝 0) :=
  (ColdSample.absolute op bnd sm (Wrapped.measurable b opΓ.measurableSet) ha
    large size (fun n => prediction A G b α (L n))).mpr
      ((two_terms A G op bnd sm h p opΓ bd smΓ ha).comp large)

include ht

omit ht size in
theorem transfer {R : ℝ} :
    Tendsto (fun n => areaInv d (L n) * statistic b opΓ.measurableSet α (sites bnd (L n) (θ n)) -
      prediction A G b α (L n)) atTop (𝓝 R) ↔
    Tendsto (fun n => SamplingFloor.error (statistic b opΓ.measurableSet α) bnd (L n) (θ n))
      atTop (𝓝 R) := by
  have k := (two_terms A G op bnd sm h p opΓ bd smΓ ha).comp large
  constructor
  · intro z
    have a := z.sub k
    rw [sub_zero] at a
    apply a.congr
    intro n
    simp only [Function.comp_apply,SamplingFloor.error]
    ring
  intro z
  have a := z.add k
  rw [add_zero] at a
  apply a.congr
  intro n
  simp only [Function.comp_apply,SamplingFloor.error]
  ring

theorem criterion :
    Tendsto (fun n => areaInv d (L n) * statistic b opΓ.measurableSet α (sites bnd (L n) (θ n)) -
      prediction A G b α (L n)) atTop (𝓝 0) ↔
    ∀ k, coeff (filled (Wrapped.block b Γ)) k ≠ 0 →
      Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) k : ℝ))
        atTop (𝓝 (width (halfArea A) (vec k))) :=
  (transfer (θ:=θ) A G op bnd sm h p opΓ bd smΓ ha large).trans
    (ColdSample.criterion op bnd sm (Wrapped.measurable b opΓ.measurableSet)
      ha large size ht A)

theorem extra_cost (F : (d → ℤ) → ℝ)
    (count : ∀ k, Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) k : ℝ))
      atTop (𝓝 (width (halfArea A) (vec k) + F k)))
    {R : ℝ} (lim : Tendsto (fun n =>
      areaInv d (L n) * statistic b opΓ.measurableSet α (sites bnd (L n) (θ n)) -
        prediction A G b α (L n)) atTop (𝓝 R)) :
    (∀ k, 0 ≤ F k) ∧
    Summable (fun k => Sampling.weight (coeff (filled (Wrapped.block b Γ))) k * F k) ∧
    (∑' k, Sampling.weight (coeff (filled (Wrapped.block b Γ))) k * F k) ≤ R := by
  have v := (transfer (θ:=θ) A G op bnd sm h p opΓ bd smΓ ha large).mp lim
  exact ColdSample.lower op bnd sm (Wrapped.measurable b opΓ.measurableSet)
    ha large size ht A F count v

#print axioms absolute
#print axioms criterion
#print axioms extra_cost

end Lattice.ColdCriterion
