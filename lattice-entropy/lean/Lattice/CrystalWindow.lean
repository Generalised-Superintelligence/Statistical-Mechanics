module

public import Lattice.CrystalIncrement

/-!
# Sampling and agreement at the level of the physical observables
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
open Lattice.TangentLaw (Avoids)
open Lattice.RotationGroup
open Lattice.RotationCut (Space rotate)
open Lattice.SamplingPoly (FlatBoundary)
open Continuum.GraphArea (area)
namespace Lattice.CrystalWindow

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {bd : Bornology.IsBounded D} {g : UnitAddTorus d → ℝ}
  {mg : Measurable g} {x : Coordinates g} {f : ℝ → ℝ}
  {τ : Measure (Sphere (EuclideanSpace ℝ d))}
  {P : Prop} {α t₀ : ℝ}
  {L T : ℕ → ℝ} {θ : ℕ → d → ℝ} {Q : ℕ → Finset (d → ℤ) → ℝ}

structure Estimates (mg : Measurable g) (bd : Bornology.IsBounded D)
    (P : Prop) (x : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d))) : Prop where
  sampling : ∀ {f}, Test f → ∀ t₀, 0 < t₀ →
    EdgeSampling.Estimate bd P x τ t₀ f (fun s => Observable (valid mg 0 s) f)
  criterion : ∀ {f}, Test f → ∀ {L T : ℕ → ℝ} {θ : ℕ → d → ℝ}
    {Q : ℕ → Finset (d → ℤ) → ℝ},
    Tendsto L atTop atTop → (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
    (∀ i, θ i ∈ unitCell) → (∀ i, Observable (valid mg 0 (T i)) f (Q i)) →
    Result bd x τ f L T θ Q

def AllShifts (mg : Measurable g) (bd : Bornology.IsBounded D)
    (x : Coordinates g) (τ : Measure (Sphere (EuclideanSpace ℝ d))) :=
  ∀ {f}, Test f → ∀ {L T : ℕ → ℝ} {θ : ℕ → d → ℝ}
    {Q : ℕ → Finset (d → ℤ) → ℝ},
    Tendsto L atTop atTop → (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
    (∀ i, θ i ∈ unitCell) → (∀ i, Observable (valid mg 0 (T i)) f (Q i)) →
    Tendsto (error bd x τ f L T θ Q) atTop (𝓝 0)

theorem estimates [IsFiniteMeasure τ] (hg : ContDiff ℝ ∞ (lift g))
    (law : EdgeLaw.Laws mg bd P x τ) : Estimates mg bd P x τ :=
  ⟨fun t _ u => CrystalDefect.sampling hg law t u,
    fun {_} t {_} {_} {_} {_} large pos cool shift o =>
      CrystalDefect.result hg law t large pos cool shift o⟩

theorem all_shifts [IsFiniteMeasure τ] (hg : ContDiff ℝ ∞ (lift g))
    (w : TangentLaw.Agreement mg bd x τ) : AllShifts mg bd x τ := by
  intro f t L T θ Q large pos cool cell o
  rcases t with rfl|⟨α,hα,rfl⟩
  · rw [CrystalDefect.number (mg := mg) x o]
    exact (w zero_lt_one (Q := fun i => SiteTrace.excess (valid mg 0 (T i)) (entropy 1))
      large pos cool cell (fun _ => Or.inl rfl)).2
  · rw [CrystalDefect.renyi x hα]
    exact (w hα (Q := Q) large pos cool cell
      (fun i => (CrystalTrace.entropy_iff (mg := mg) (μ := 0) hg (pos i) hα).mp (o i))).1

def Universal (D : Set (d → ℝ)) :=
  ∃ (b : Bornology.IsBounded D) (U : Finset (Patch (region D))) (A : Partition U),
    IsOpen D ∧ D.Nonempty ∧ Smooth (region D) ∧
    ∀ {g : UnitAddTorus d → ℝ} (mg : Measurable g), ContDiff ℝ ∞ (lift g) →
      SlabResponse.Regular g 0 → ∀ x : Coordinates g, AllShifts mg b x (area A)

theorem rotations [Nonempty d] (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D)) :
    ∀ᵐ u : Rotation (Space d) ∂haar _, Universal (rotate u D) := by
  filter_upwards [RotationLaw.almost_every op bd ne sm] with u hu
  obtain ⟨b,U,A,o,n,s,h⟩ := hu
  exact ⟨b,U,A,o,n,s,fun {_} m hg r y => all_shifts (mg := m) hg (h m hg r y)⟩

#print axioms rotations

end Lattice.CrystalWindow
