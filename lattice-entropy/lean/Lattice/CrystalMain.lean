module

public import Lattice.CrystalWindow

/-!
# The lattice entropy theorems in the notation of the operator traces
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
open Lattice.CrystalWindow (Estimates AllShifts Universal)
open Lattice.CrystalIncrement (Insertion)
namespace Lattice.CrystalMain

variable {d : Type*} [Fintype d] [Nonempty d] [LinearOrder d]
  {D : Set (d → ℝ)} {bd : Bornology.IsBounded D}
  {e g : UnitAddTorus d → ℝ} {μ : ℝ}
  {mg : Measurable g} {x : Coordinates g}
  {U : Finset (Patch (region D))} {A : Partition U}

/-- The same measure gives the excess exit counts, the entropy cost,
and the variance cost. Every test has a continuous insertion rule. -/
structure Layers (mg : Measurable g) (bd : Bornology.IsBounded D)
    (x : Coordinates g) (A : Partition U) (L : ℕ → ℝ) (θ : ℕ → d → ℝ)
    (N : RootNormal.Field D) (σ : Measure (Layer d)) : Prop where
  distribution : LayerExit.Joint bd A L θ N σ
  increments : ∀ {f}, Test f → ∀ r : Insertion mg f,
    ∀ {T : ℕ → ℝ} {Q : ℕ → Finset (d → ℤ) → ℝ},
      (∀ i, 0 ≤ T i) → Tendsto T atTop (𝓝 0) →
      (∀ i, Observable (valid mg 0 (T i)) f (Q i)) →
      Tendsto (error bd x (area A) f L T θ Q) atTop (𝓝 (∫ z, RootLayer.cost N r z ∂σ))
  comparison : ∀ {f}, Test f → ∀ r : Insertion mg f,
    Summable (extra g (rate N σ)) ∧
      (∑' h, extra g (rate N σ) h) ≤ ∫ z, RootLayer.cost N r z ∂σ ∧
      (f = variance → (∑' h, extra g (rate N σ) h) = ∫ z, RootLayer.cost N r z ∂σ)

structure SmoothCut (mg : Measurable g) (bd : Bornology.IsBounded D)
    (x : Coordinates g) (A : Partition U) : Prop where
  estimates : Estimates mg bd (Sections D) x (area A)
  layers : ∃ N : RootNormal.Field D, ∀ {L : ℕ → ℝ} {θ : ℕ → d → ℝ},
    Tendsto L atTop atTop → (∀ i, θ i ∈ unitCell) →
    ∃ (k : ℕ → ℕ) (σ : Measure (Layer d)), StrictMono k ∧ Layers mg bd x A (L ∘ k) (θ ∘ k) N σ
  untied : Avoids g (area A) → AllShifts mg bd x (area A)
  rotations : ∀ᵐ u : Rotation (Space d) ∂haar _, Universal (rotate u D)

theorem smooth (hg : ContDiff ℝ ∞ (lift g)) (reg : SlabResponse.Regular g 0)
    (op : IsOpen D) (ne : D.Nonempty) (sm : Smooth (region D))
    (w : CrystalLaw.SmoothLaws mg bd x A) : SmoothCut mg bd x A := by
  obtain ⟨N⟩ := RootNormal.select bd sm
  refine ⟨CrystalWindow.estimates hg w.estimates,⟨N,?_⟩,
    fun a => CrystalWindow.all_shifts (mg := mg) hg (w.untied a),
    CrystalWindow.rotations op bd ne sm⟩
  intro L θ large cell
  obtain ⟨k,σ,hk,j⟩ := LayerExit.joint A op bd ne sm large cell N
  have t := j.traces mg hg reg x
  refine ⟨k,σ,hk,j,?_,?_⟩
  · intro f test r T Q pos cool o
    exact CrystalIncrement.limit t hg test pos cool o r
  · intro f test r
    exact CrystalIncrement.compare t w.estimates hg j.pairs
      (large.comp hk.tendsto_atTop) (fun _ => cell _) test r

structure Conclusion (mg : Measurable g) (x : Coordinates g) : Prop where
  traces : ∀ {f}, Test f → ∀ {T}, 0 ≤ T → ∃! Q, Symmetric (valid mg 0 T) f Q
  rules : ∀ {f}, Test f → Nonempty (Insertion mg f)
  windows : ∀ {D : Set (d → ℝ)}, IsOpen D → ∀ bd : Bornology.IsBounded D, D.Nonempty →
    (Smooth (region D) → ∃ (U : Finset (Patch (region D))) (A : Partition U),
      SmoothCut mg bd x A) ∧
    (FlatBoundary (region D) → interior (closure (region D)) = region D →
      ∃ A : CrossPoly.Cover (region D), Estimates mg bd True x (CrossPoly.area A) ∧
        AllShifts mg bd x (CrossPoly.area A))

omit [Nonempty d] [LinearOrder d] [Fintype d] in
theorem occupation_shift (e : UnitAddTorus d → ℝ) (μ T : ℝ) :
    occupation (fun z => e z-μ) 0 T = occupation e μ T := by
  simp [occupation,Cooling.seaSet]

/-- Theorems 1 and 2. The only assumptions on the symbol are smoothness
of its periodic lift and regularity at the specified chemical potential. -/
theorem sampling (he : ContDiff ℝ ∞ (lift e)) (reg : SlabResponse.Regular e μ) :
    ∃ x : Coordinates (fun z => e z-μ),
      Conclusion (WarmMoment.measurable_of_smooth (SlabResponse.shift he reg).1) x := by
  obtain ⟨x,w⟩ := CrystalLaw.theorem_two he reg
  obtain ⟨hg,r⟩ := SlabResponse.shift he reg
  have m := WarmMoment.measurable_of_smooth hg
  refine ⟨x,fun {_} t {_} pos => CrystalDefect.traces m hg t pos,
    fun {_} t => CrystalIncrement.exists_insertion m t,?_⟩
  intro D op bd ne
  obtain ⟨s,p⟩ := w op bd ne
  constructor
  · intro sm
    obtain ⟨U,A,h⟩ := s sm
    exact ⟨U,A,smooth hg r op ne sm h⟩
  · intro flat ro
    obtain ⟨A,a,b⟩ := p flat ro
    let _ := CrossPoly.area_finite A (Atoms.opened op) (Atoms.bounded bd)
    exact ⟨A,CrystalWindow.estimates hg a,CrystalWindow.all_shifts (mg := m) hg b⟩

#print axioms sampling

end Lattice.CrystalMain
