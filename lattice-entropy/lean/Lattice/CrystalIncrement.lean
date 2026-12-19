module

public import Lattice.CrystalDefect

/-!
# The common limiting measure determines the errors in both operator traces
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
open Lattice.Cooling (valid occupation)
open Lattice.LevelChart (Coordinates lift)
open Lattice.LayerTransfer (variance)
open Lattice.CrystalTrace (Observable Symmetric)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal (unitCell)
open Lattice.EdgeFormula (cold)
open Lattice.CoolCriterion (exits kernel extra varianceError entropyError)
open Lattice.PulseLaw (excess)
open Continuum.Renyi (entropy)
open Continuum.Directions (Sphere)
open Lattice.RootLayer (Layer)
open Lattice.CrystalDefect (Test error Result)
open Lattice.LayerPair (rate)
open Lattice.Atoms (region)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.LocalRule (Rule)
open Lattice.Symbol (sea)
open Lattice.SampleRemainder (Sections)
namespace Lattice.CrystalIncrement

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {bd : Bornology.IsBounded D} {g : UnitAddTorus d → ℝ}
  {mg : Measurable g} {x : Coordinates g} {f : ℝ → ℝ}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))}
  {P : Prop} {α t₀ : ℝ}
  {L T : ℕ → ℝ} {θ : ℕ → d → ℝ} {Q : ℕ → Finset (d → ℤ) → ℝ}
variable [LinearOrder d] {U : Finset (Patch (region D))}
  {A : Partition U} {N : RootNormal.Field D} {σ : Measure (Layer d)}

abbrev Insertion (mg : Measurable g) (f : ℝ → ℝ) :=
  Rule (SiteTrace.trace (sea (Cooling.sea_meas mg 0)) f)

omit [LinearOrder d] in
theorem exists_insertion (mg : Measurable g) (t : Test f) : Nonempty (Insertion mg f) := by
  rcases t with rfl|⟨α,hα,rfl⟩
  · exact ⟨OuterVariance.varianceRule _⟩
  · exact ⟨TraceLimit.entropy_trace_rule _ hα⟩

theorem limit [IsFiniteMeasure τ] (w : RootCost.Represents mg bd x τ L θ N σ)
    (hg : ContDiff ℝ ∞ (lift g)) (t : Test f)
    (pos : ∀ i, 0 ≤ T i) (cool : Tendsto T atTop (𝓝 0))
    (o : ∀ i, Observable (valid mg 0 (T i)) f (Q i)) (r : Insertion mg f) :
    Tendsto (error bd x τ f L T θ Q) atTop (𝓝 (∫ z, RootLayer.cost N r z ∂σ)) := by
  rcases t with rfl|⟨α,hα,rfl⟩
  · rw [CrystalDefect.number (mg := mg) x o]
    exact w.variance pos cool r
  · rw [CrystalDefect.renyi x hα]
    exact w.entropy pos cool hα (Q := Q)
      (fun i => (CrystalTrace.entropy_iff (mg := mg) (μ := 0) hg (pos i) hα).mp (o i)) r

/-- The integrated insertion cost dominates the weighted pair count.
Equality holds for variance. -/
theorem compare [IsFiniteMeasure τ] (w : RootCost.Represents mg bd x τ L θ N σ)
    (law : EdgeLaw.Laws mg bd P x τ) (hg : ContDiff ℝ ∞ (lift g))
    (pairs : ∀ h, exits bd τ L θ h (rate N σ h))
    (large : Tendsto L atTop atTop) (cell : ∀ i, θ i ∈ unitCell)
    (t : Test f) (r : Insertion mg f) :
    Summable (extra g (rate N σ)) ∧
      (∑' h, extra g (rate N σ) h) ≤ ∫ z, RootLayer.cost N r z ∂σ ∧
      (f = variance → (∑' h, extra g (rate N σ) h) = ∫ z, RootLayer.cost N r z ∂σ) := by
  let Y : ℕ → Finset (d → ℤ) → ℝ := fun _ => SiteTrace.excess (valid mg 0 0) f
  have z : ∀ i, Observable (valid mg 0 0) f (Y i) := fun _ => Or.inl rfl
  have pos : ∀ _ : ℕ, (0:ℝ) ≤ 0 := fun _ => le_rfl
  have lim := limit (T := fun _ => 0) (Q := Y) w hg t pos tendsto_const_nhds z r
  have k := CrystalDefect.result (T := fun _ => 0) (Q := Y)
    hg law t large pos tendsto_const_nhds cell z
  obtain ⟨_,s,b,e⟩ := k.cost _ pairs
  exact ⟨s,b _ lim,fun v => tendsto_nhds_unique (e v) lim⟩

#print axioms compare

end Lattice.CrystalIncrement
