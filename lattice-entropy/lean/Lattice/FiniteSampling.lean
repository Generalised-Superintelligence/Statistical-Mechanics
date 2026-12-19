module

public import Lattice.RationalSampling
public import Lattice.LayerBasis

/-!
# Finite tests for the lattice entropy correction
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
open Lattice.Atoms (region)
open Lattice.CoolCriterion (kernel exits)
open Lattice.Crystal (unitCell)
open Lattice.CrystalDefect (error Test)
open Lattice.CrystalTrace (Observable)
open Lattice.Cooling (valid)
open Lattice.LevelChart (Coordinates lift)
open Lattice.LayerSlice (Directions)
open Lattice.LayerPair (rate)
open Lattice.LayerGenerators (planes Generates)
open Lattice.RationalSampling (active)
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
namespace Lattice.FiniteSampling

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}
  {bd : Bornology.IsBounded D} {U : Finset (Patch (region D))}
  {L T : ℕ → ℝ} {θ : ℕ → d → ℝ} {g : UnitAddTorus d → ℝ}
  {f : ℝ → ℝ} {Q : ℕ → Finset (d → ℤ) → ℝ}
  {S P : Set (d → ℤ)}

/-- An identity about the sample alone. The set of steps to be tested
may be chosen without knowing the shifts or scales. -/
theorem determine (A : Partition U) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D)) (gen : Generates (area A) S P)
    (large : Tendsto L atTop atTop) (cell : ∀ i, θ i ∈ unitCell)
    (checked : ∀ i ∈ P, exits bd (area A) L θ i 0) :
    ∀ h ∈ S, exits bd (area A) L θ h 0 := by
  let _ : LinearOrder d := LinearOrder.lift' (Fintype.equivFin d) (Fintype.equivFin d).injective
  obtain ⟨N⟩ := RootNormal.select bd sm
  intro h y
  rw [exits]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra no
  obtain ⟨j,hj,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  obtain ⟨k,σ,hk,a⟩ := LayerExit.joint A op bd ne sm (large.comp hj.tendsto_atTop)
    (θ := θ ∘ j) (fun _ => cell _) N
  let _ := a.finite
  have v (i) (u : i ∈ P) : rate N σ i = 0 := by
    have b := a.pairs i
    have c := checked i u
    rw [exits] at b c
    exact add_left_cancel (tendsto_nhds_unique b
      ((c.comp hj.tendsto_atTop).comp hk.tendsto_atTop))
  have e := a.pairs h
  rw [LayerGenerators.propagate a.stationary a.rational gen v h y,exits] at e
  obtain ⟨n,good⟩ := (Metric.tendsto_nhds.mp e ε he).exists
  exact bad (k n) good

def modes (τ : Measure (Directions d)) (g : UnitAddTorus d → ℝ) :=
  {h | kernel g h ≠ 0 ∧ active τ h}

theorem criterion (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g))
    (reg : SlabResponse.Regular g 0) (x : Coordinates g) (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
    (sub : P ⊆ modes (area A) g) (gen : Generates (area A) (modes (area A) g) P)
    (test : Test f) (large : Tendsto L atTop atTop)
    (pos : ∀ i, 0 ≤ T i) (cool : Tendsto T atTop (𝓝 0)) (cell : ∀ i, θ i ∈ unitCell)
    (obs : ∀ i, Observable (valid mg 0 (T i)) f (Q i)) :
    Tendsto (error bd x (area A) f L T θ Q) atTop (𝓝 0) ↔
      ∀ h ∈ P, exits bd (area A) L θ h 0 := by
  rw [RationalSampling.criterion mg hg reg x A op bd ne sm test large pos cool cell obs]
  exact ⟨fun t h u => t h (sub u).1 (sub u).2,
    fun t h k a => determine A op bd ne sm gen large cell t h ⟨k,a⟩⟩

/-- Finitely many rational normal axes of positive area give a finite
test. One list works for all orders, both entropy traces, variance,
and every sequence of scales, temperatures and shifts. -/
theorem finite (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g))
    (reg : SlabResponse.Regular g 0) (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
    (few : (planes (area A)).Finite) :
    ∃ F : Finset (d → ℤ), (F : Set (d → ℤ)) ⊆ modes (area A) g ∧
      Generates (area A) (modes (area A) g) F ∧
      ∀ (x : Coordinates g) {f}, Test f → ∀ {L T : ℕ → ℝ} {θ : ℕ → d → ℝ}
        {Q : ℕ → Finset (d → ℤ) → ℝ},
        Tendsto L atTop atTop → (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
        (∀ i, θ i ∈ unitCell) → (∀ i, Observable (valid mg 0 (T i)) f (Q i)) →
        (Tendsto (error bd x (area A) f L T θ Q) atTop (𝓝 0) ↔
          ∀ h ∈ F, exits bd (area A) L θ h 0) := by
  obtain ⟨F,s,v⟩ := LayerGenerators.finite few (modes (area A) g)
  refine ⟨F,s,v,?_⟩
  intro x f t L T θ Q large pos cool cell obs
  exact criterion mg hg reg x A op bd ne sm s v t large pos cool cell obs

#print axioms determine
#print axioms finite

/-- At most d−1 exit counts per distinct tangent lattice of positive
area suffice. The list is independent of the trace, the order and
the sampling sequence. Some test steps may lie outside the Fourier
support, but neither implication is lost. -/
theorem bounded (mg : Measurable g) (hg : ContDiff ℝ ∞ (lift g))
    (reg : SlabResponse.Regular g 0) (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
    (few : (planes (area A)).Finite) :
    ∃ F : Finset (d → ℤ),
      F.card ≤ (planes (area A)).ncard * (Fintype.card d - 1) ∧
      ∀ (x : Coordinates g) {f}, Test f → ∀ {L T : ℕ → ℝ} {θ : ℕ → d → ℝ}
        {Q : ℕ → Finset (d → ℤ) → ℝ},
        Tendsto L atTop atTop → (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
        (∀ i, θ i ∈ unitCell) → (∀ i, Observable (valid mg 0 (T i)) f (Q i)) →
        (Tendsto (error bd x (area A) f L T θ Q) atTop (𝓝 0) ↔
          ∀ h ∈ F, exits bd (area A) L θ h 0) := by
  obtain ⟨F,c,u,v⟩ := LayerBasis.compress few (modes (area A) g)
  refine ⟨F,c,?_⟩
  intro x f t L T θ Q large pos cool cell obs
  rw [RationalSampling.criterion mg hg reg x A op bd ne sm t large pos cool cell obs]
  constructor
  · intro w
    exact determine A op bd ne sm v large cell (fun h p => w h p.1 p.2)
  · intro w h k a
    exact determine A op bd ne sm u large cell w h ⟨k,a⟩

/-- A second list depends on the geometry alone. If the exit counts
agree on this list, every shift-sampling test agrees for every regular
dispersion. If one dispersion sees the list in its Fourier support,
agreement for just one of its observables suffices. -/
theorem universal (A : Partition U)
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty) (sm : Smooth (region D))
    (few : (planes (area A)).Finite) :
    ∃ F : Finset (d → ℤ),
      F.card ≤ (planes (area A)).ncard * (Fintype.card d - 1) ∧
      ∀ {L : ℕ → ℝ} {θ : ℕ → d → ℝ},
        Tendsto L atTop atTop → (∀ i, θ i ∈ unitCell) →
        ((∀ h ∈ F, exits bd (area A) L θ h 0) ↔
          ∀ h, exits bd (area A) L θ h 0) := by
  obtain ⟨F,c,u,_⟩ := LayerBasis.compress few univ
  refine ⟨F,c,?_⟩
  intro L θ large cell
  exact ⟨fun w h => determine A op bd ne sm u large cell w h (mem_univ _),fun w h _ => w h⟩

#print axioms bounded
#print axioms universal

end Lattice.FiniteSampling
