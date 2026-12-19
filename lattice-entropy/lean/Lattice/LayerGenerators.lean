module

public import Lattice.LayerPeriods
public import Lattice.LayerSupport
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A finite list of translations for each tangent lattice
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical RealInnerProductSpace
open Lattice.Atoms (vec)
open Lattice.LayerSlice (Directions)
open Lattice.LayerAxis (axis)
open Lattice.RootLayer (Layer)
open Lattice.RootNormal (height)
open Lattice.LayerStationary (tie Invariant)
open Lattice.LayerPair (rate)
open Lattice.LayerPeriods (periods zero_iff)
namespace Lattice.LayerGenerators

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {σ : Measure (Layer d)} {f : RootNormal.Field D} {τ : Measure (Directions d)}
  {S P : Set (d → ℤ)}

/-- Each relevant tangent lattice occurs once, even if infinitely
many integer multiples represent its normal. -/
def planes (τ : Measure (Directions d)) : Set (Set (d → ℤ)) :=
  {H | ∃ b : d → ℤ, b ≠ 0 ∧ 0 < τ (axis b) ∧ H = {h | ⟪vec b,vec h⟫ = 0}}

/-- The test set P generates the required displacements S separately
inside each tangent lattice. Real linear span would not suffice. -/
def Generates (τ : Measure (Directions d)) (S P : Set (d → ℤ)) :=
  ∀ H ∈ planes τ, S ∩ H ⊆ (Submodule.span ℤ (P ∩ H) : Set (d → ℤ))

/-- The selected translations themselves belong to the given set.
A basis of the span need not have this property. -/
theorem choose (S : Set (d → ℤ)) :
    ∃ F : Finset (d → ℤ), (F : Set (d → ℤ)) ⊆ S ∧
      Submodule.span ℤ S = Submodule.span ℤ (F : Set (d → ℤ)) :=
  (Submodule.fg_span_iff_fg_span_finset_subset S).mp (IsNoetherian.noetherian _)

theorem finite (a : (planes τ).Finite) (S : Set (d → ℤ)) :
    ∃ P : Finset (d → ℤ), (P : Set (d → ℤ)) ⊆ S ∧ Generates τ S P := by
  choose F sub gen using fun H : Set (d → ℤ) => choose (S ∩ H)
  let K := ⋃ H ∈ planes τ, (F H : Set (d → ℤ))
  have k : K.Finite := a.biUnion fun H _ => (F H).finite_toSet
  refine ⟨k.toFinset,?_,?_⟩
  · rw [k.coe_toFinset]
    exact iUnion₂_subset fun H _ => (sub H).trans inter_subset_left
  · intro H h i t
    have u : i ∈ Submodule.span ℤ (S ∩ H) := Submodule.subset_span t
    rw [gen H] at u
    rw [k.coe_toFinset]
    apply Submodule.span_mono _ u
    intro j y
    exact ⟨mem_iUnion₂.mpr ⟨H,h,y⟩,(sub H y).2⟩

/-- Once the selected displacements have zero rate, their periods
propagate to all integer combinations on the same layer. -/
theorem propagate [IsFiniteMeasure σ] (s : Invariant f σ)
    (r : ∀ᵐ z ∂σ, LayerSupport.Rational f τ z)
    (g : Generates τ S P) (zero : ∀ h ∈ P, rate f σ h = 0) :
    ∀ h ∈ S, rate f σ h = 0 := by
  have per (i : d → ℤ) : ∀ᵐ z ∂σ, i ∈ P → z ∈ tie f i → i ∈ periods f z := by
    by_cases u : i ∈ P
    · exact ((zero_iff s).mp (zero _ u)).mono fun _ y _ => y
    exact ae_of_all _ fun _ y => (u y).elim
  intro h a
  apply (zero_iff s).mpr
  filter_upwards [r,ae_all_iff.mpr per] with z b w
  intro t
  obtain ⟨v,m,⟨c,n,e⟩,p⟩ := b
  let H := {i : d → ℤ | ⟪vec v,vec i⟫ = 0}
  have y : H ∈ planes τ := ⟨v,m,p,rfl⟩
  have eq (i : d → ℤ) : z ∈ tie f i ↔ i ∈ H := by
    change height (f.normal z.1) i = 0 ↔ ⟪vec v,vec i⟫ = 0
    rw [e,mul_eq_zero,or_iff_right n]
  have cover : Submodule.span ℤ (P ∩ H) ≤ (periods f z).toIntSubmodule := by
    apply Submodule.span_le.mpr
    intro i j
    exact w i j.1 ((eq i).mpr j.2)
  exact cover (g H y ⟨a,(eq h).mp t⟩)

#print axioms finite
#print axioms propagate

end Lattice.LayerGenerators
