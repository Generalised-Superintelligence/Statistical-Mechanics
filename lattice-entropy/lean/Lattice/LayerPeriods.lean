module

public import Lattice.LayerPair

/-!
# Periods of a partially occupied tangent layer
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
open Lattice.RootBits Lattice.RootLayer
open Lattice.RootNormal (height)
open Lattice.LayerMove (move move_cont)
open Lattice.LayerStationary (tie tie_meas Invariant)
open Lattice.LayerPair (rate absent)
namespace Lattice.LayerPeriods

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {σ : Measure (Layer d)} {f : RootNormal.Field D} {h : d → ℤ}

/-- Periods are taken along the tied plane through the origin. -/
def periods (f : RootNormal.Field D) (z : Layer d) : AddSubgroup (d → ℤ) where
  carrier := {h | height (f.normal z.1) h = 0 ∧ ∀ i, height (f.normal z.1) i = 0 →
    (i ∈ bits z.2 ↔ i+h ∈ bits z.2)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,pa⟩ ⟨hb,pb⟩
    refine ⟨by rw [map_add,ha,hb,add_zero],?_⟩
    intro i t
    rw [← add_assoc]
    exact (pa i t).trans (pb _ (by rw [map_add,t,ha,add_zero]))
  neg_mem' := by
    rintro a ⟨ha,pa⟩
    refine ⟨by rw [map_neg,ha,neg_zero],?_⟩
    intro i t
    simpa using (pa (i + -a) (by rw [map_add,map_neg,t,ha,neg_zero,add_zero])).symm

variable [IsFiniteMeasure σ]

/-- If h costs nothing, every occupied site on the tied layer has
an occupied successor, almost surely. Shift the root to i before using
the vanishing of the occupied–vacant pair count. -/
theorem forward (s : Invariant f σ) (no : rate f σ h = 0) :
    ∀ᵐ z ∂σ, z ∈ tie f h → ∀ i, z ∈ tie f i → i ∈ bits z.2 → i+h ∈ bits z.2 := by
  have v : ∀ᵐ z ∂σ, z ∈ tie f h → z ∉ absent h := by
    apply (ae_restrict_iff' (tie_meas f h)).mp
    rw [ae_iff]
    rw [rate,measureReal_eq_zero_iff] at no
    simpa using no
  have g (i : d → ℤ) : ∀ᵐ z ∂σ, z ∈ tie f i → move i z ∈ tie f h → move i z ∉ absent h := by
    apply (ae_restrict_iff' (tie_meas f i)).mp
    apply ae_of_ae_map (move_cont i).measurable.aemeasurable
      (p := fun v => v ∈ tie f h → v ∉ absent h)
    rw [s i]
    exact ae_restrict_of_ae v
  filter_upwards [ae_all_iff.mpr g] with z u
  intro t i j a
  by_contra b
  apply u i j t
  exact ⟨by simpa [move] using a,b⟩

/-- An exit defect vanishes exactly when its step is a period almost
everywhere on the layers to which it is tangent. -/
theorem zero_iff (s : Invariant f σ) :
    rate f σ h = 0 ↔ ∀ᵐ z ∂σ, z ∈ tie f h → h ∈ periods f z := by
  constructor
  · intro no
    have rev : rate f σ (-h) = 0 := (LayerPair.symmetric s h).trans no
    filter_upwards [forward s no,forward s rev] with z p q
    intro t
    have a : height (f.normal z.1) h = 0 := t
    have b : z ∈ tie f (-h) := by simp [tie,a]
    refine ⟨a,fun i j => ⟨p t i j,?_⟩⟩
    have c : height (f.normal z.1) i = 0 := j
    have w : z ∈ tie f (i+h) := by simp [tie,a,c]
    simpa using q b (i+h) w
  · intro per
    rw [rate,measureReal_eq_zero_iff]
    suffices v : ∀ᵐ z ∂σ.restrict (tie f h), z ∉ absent h by
      simpa using ae_iff.mp v
    filter_upwards [(ae_restrict_iff' (tie_meas f h)).mpr per] with z u
    rintro ⟨a,b⟩
    exact b (by simpa using (u.2 0 (map_zero _)).mp a)

#print axioms zero_iff

end Lattice.LayerPeriods
