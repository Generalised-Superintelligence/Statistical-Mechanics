module

public import Lattice.LayerSupport
public import Lattice.CrystalMain

/-!
# Only rational normal directions can obstruct the geometric area formula
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical RealInnerProductSpace ContDiff ENNReal
open Lattice.Atoms (vec region)
open Lattice.LayerAxis (axis)
open Lattice.LayerSlice (Directions)
open Lattice.CoolCriterion (kernel exits)
open Lattice.Crystal (unitCell)
open Lattice.CrystalDefect (error Test)
open Lattice.CrystalTrace (Observable)
open Lattice.CrystalWindow (AllShifts)
open Lattice.Cooling (valid)
open Lattice.LevelChart (Coordinates lift)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
namespace Lattice.RationalSampling

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {bd : Bornology.IsBounded D} {U : Finset (Patch (region D))}
  {L T : ℕ → ℝ} {θ : ℕ → d → ℝ} {h : d → ℤ}
  {e g : UnitAddTorus d → ℝ} {μ : ℝ}
  {f : ℝ → ℝ} {Q : ℕ → Finset (d → ℤ) → ℝ}
  {τ : Measure (Directions d)}

/-- Temperature and the choice of dispersion do not enter this test.
An exit can cost extra only if it is perpendicular to an integer axis
carrying positive surface area. The zero displacement is harmless. -/
def active (τ : Measure (Directions d)) (h : d → ℤ) :=
  h ≠ 0 ∧ ∃ b : d → ℤ, b ≠ 0 ∧ 0 < τ (axis b) ∧ ⟪vec b,vec h⟫ = 0

theorem automatic (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (sm : Smooth (region D)) (large : Tendsto L atTop atTop)
    (cell : ∀ i, θ i ∈ unitCell) (miss : ¬ active (area A) h) :
    exits bd (area A) L θ h 0 := by
  by_cases zero : h = 0
  · rw [exits,add_zero]
    exact TangentExit.exits A op bd sm large cell (fun t => (t zero).elim)
  let _ : LinearOrder d := LinearOrder.lift' (Fintype.equivFin d) (Fintype.equivFin d).injective
  obtain ⟨N⟩ := RootNormal.select bd sm
  rw [exits]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra no
  obtain ⟨j,hj,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  obtain ⟨_,_,a,ν,k,_,l,size,shift⟩ :=
    RootSequence.pick op bd sm (large.comp hj.tendsto_atTop) (θ := θ ∘ j) (fun _ => cell _)
  have t := LayerExit.all_steps A sm l N h
  rw [LayerSupport.localized A sm l N h (fun b n p e => miss ⟨zero,b,n,p,e⟩),exits] at t
  obtain ⟨n,good⟩ := (Metric.tendsto_nhds.mp t ε he).exists
  rw [size,shift] at good
  exact bad (k n) good

variable [Nonempty d]

/-- A reduced necessary and sufficient criterion. The Fourier modes
need to be checked only on the indicated union of tangent sublattices. -/
theorem criterion (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g))
    (reg : SlabResponse.Regular g 0) (x : Coordinates g) (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
    (test : Test f) (large : Tendsto L atTop atTop)
    (pos : ∀ i, 0 ≤ T i) (cool : Tendsto T atTop (𝓝 0)) (cell : ∀ i, θ i ∈ unitCell)
    (obs : ∀ i, Observable (valid mg 0 (T i)) f (Q i)) :
    Tendsto (error bd x (area A) f L T θ Q) atTop (𝓝 0) ↔
      ∀ h, kernel g h ≠ 0 → active (area A) h → exits bd (area A) L θ h 0 := by
  have r := CrystalDefect.result hg (EdgeLaw.smooth mg hg reg x A op bd ne sm)
    test large pos cool cell obs
  rw [r.agrees]
  refine ⟨fun t h k _ => t h k,?_⟩
  intro u h k
  by_cases a : active (area A) h
  · exact u h k a
  exact automatic A op bd sm large cell a

theorem agreement (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g))
    (reg : SlabResponse.Regular g 0) (x : Coordinates g) (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
    (miss : ∀ h, kernel g h ≠ 0 → ¬ active (area A) h) :
    AllShifts mg bd x (area A) := by
  intro f q L T θ Q large pos cool cell obs
  rw [criterion mg hg reg x A op bd ne sm q large pos cool cell obs]
  exact fun h nz a => (miss h nz a).elim

/-- Simultaneously for all tests, arbitrary shifts and every cooling
schedule, including zero temperature. No bound on the number of line
sections or nonvanishing curvature is required. -/
theorem no_rational_normals (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
    (null : ∀ b : d → ℤ, b ≠ 0 → area A (axis b) = 0)
    (he : ContDiff ℝ ∞ (lift e)) (reg : SlabResponse.Regular e μ) :
    ∃ x : Coordinates (fun z => e z-μ),
      AllShifts (WarmMoment.measurable_of_smooth (SlabResponse.shift he reg).1) bd x (area A) := by
  obtain ⟨s,r⟩ := SlabResponse.shift he reg
  obtain ⟨x⟩ := LevelChart.exists_coordinates s r
  refine ⟨x,agreement (WarmMoment.measurable_of_smooth s) s r x A op bd ne sm ?_⟩
  rintro h _ ⟨_,b,n,p,_⟩
  exact p.ne' (null b n)

#print axioms automatic
#print axioms criterion
#print axioms no_rational_normals

end Lattice.RationalSampling
