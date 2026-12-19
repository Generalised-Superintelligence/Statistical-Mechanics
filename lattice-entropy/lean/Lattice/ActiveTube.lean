module

public import Lattice.ActiveTubeGeometry

/-!
# A common finite active set for a family of shifts

The bounded region determines a finite candidate set. We retain exactly
those candidates that can change membership under translations in the
maximum-norm ball of radius three, irrespective of which shifts witness
the change.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Atoms Lattice.Rescale
namespace Lattice.ActiveTube

variable {d : Type*} [Fintype d]

/-- A single finite set contains every lattice site admitted by any
of the bounded translations. -/
theorem candidate_set (S : Set (d → ℝ)) (bounded : Bornology.IsBounded S) :
    ∃ F : Finset (d → ℤ), ∀ (m : d → ℤ) (u : d → ℝ),
      ‖u‖ ≤ 3 → latticeCast m+u ∈ S → m ∈ F := by
  have hb : ∀ i : d, ∃ r : ℝ, ∀ x ∈ ((fun f : d → ℝ => f i) '' S), ‖x‖ ≤ r :=
    fun i => isBounded_iff_forall_norm_le.mp (bounded.image_eval i)
  choose r hr using hb
  let k : d → ℤ := fun i => ⌈r i+3⌉
  let box : Finset (d → ℤ) := Fintype.piFinset fun i => Finset.Icc (-k i) (k i)
  refine ⟨box,?_⟩
  intro m u hu hm
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hcoord := hr i ((latticeCast m+u) i) ⟨latticeCast m+u,hm,rfl⟩
  change ‖(m i : ℝ)+u i‖ ≤ r i at hcoord
  rw [Real.norm_eq_abs,abs_le] at hcoord
  have hshift : ‖u i‖ ≤ 3 := (norm_le_pi_norm u i).trans hu
  rw [Real.norm_eq_abs,abs_le] at hshift
  have hk : r i+3 ≤ (k i : ℝ) := Int.le_ceil _
  exact ⟨by exact_mod_cast
      (show -(k i : ℝ) ≤ (m i : ℝ) by linarith [hcoord.1,hshift.2]),
    by exact_mod_cast
      (show (m i : ℝ) ≤ (k i : ℝ) by linarith [hcoord.2,hshift.1])⟩

def unstable (S : Set (d → ℝ)) (m : d → ℤ) : Prop :=
  ∃ u v : d → ℝ, ‖u‖ ≤ 3 ∧ ‖v‖ ≤ 3 ∧
    latticeCast m+u ∈ S ∧ latticeCast m+v ∉ S

/-- The sites outside the active set have one fixed membership for all
the bounded translations. -/
theorem stable_membership {S : Set (d → ℝ)} {m : d → ℤ} (h : ¬ unstable S m)
    (u v : d → ℝ) (hu : ‖u‖ ≤ 3) (hv : ‖v‖ ≤ 3) :
    latticeCast m+u ∈ S ↔ latticeCast m+v ∈ S := by
  constructor
  · intro hi
    by_contra ho
    exact h ⟨u,v,hu,hv,hi,ho⟩
  · intro hi
    by_contra ho
    exact h ⟨v,u,hv,hu,hi,ho⟩

/-- The geometrically unstable sites admit a uniform area bound and sit
inside one common finite candidate set. Every sample in the unit shift
cell is contained in that same candidate set. -/
theorem common_exact (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ V F : Finset (d → ℤ),
        areaInv d L*(V.card : ℝ) ≤ C ∧ V ⊆ F ∧
        (∀ m u, ‖u‖ ≤ 3 → latticeCast m+u ∈ L • D → m ∈ F) ∧
        (∀ θ ∈ unitCell, sites bnd L θ ⊆ F) ∧
        (∀ m, m ∈ V ↔ unstable (L • D) m) := by
  obtain ⟨R,rad⟩ := (Atoms.bounded bnd).exists_norm_le
  obtain ⟨K,thin⟩ := Continuum.GraphTube.thin (Atoms.bounded bnd) smooth (R+reach d)
  refine ⟨2*reach d*K, mul_nonneg (mul_nonneg (by norm_num) (reach_pos d).le) thin.1,?_⟩
  intro L p
  have pos := zero_lt_one.trans_le p
  obtain ⟨F,hF⟩ := candidate_set (L • D) (bnd.smul₀ L)
  let V := F.filter (unstable (L • D))
  have memV (m : d → ℤ) : m ∈ V ↔ unstable (L • D) m := by
    change m ∈ F.filter (unstable (L • D)) ↔ _
    rw [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · rintro ⟨u,v,hu,hv,hi,ho⟩
      exact ⟨hF m u hu hi,⟨u,v,hu,hv,hi,ho⟩⟩
  have card := TubeCounting.card_le_volume (enlargedTube D R L)
    (tube_measurable D R pos) (tube_finite D R pos) V (fun m hm ψ hψ => by
      obtain ⟨u,v,hu,hv,hi,ho⟩ := (memV m).mp hm
      exact cover D R rad p m u v ψ hu hv hψ hi ho)
  have area : 0 ≤ areaInv d L := by unfold areaInv; positivity
  refine ⟨V,F,(mul_le_mul_of_nonneg_left card area).trans
    (normalized_volume D thin p),Finset.filter_subset _ _,hF,?_,memV⟩
  intro θ hθ m hm
  exact hF m θ ((unit_bound θ hθ).trans (by norm_num)) ((sampled bnd L θ hθ m).mp hm)

/-- A convenient form retaining only the containment and area estimates. -/
theorem common (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ V F : Finset (d → ℤ),
        areaInv d L*(V.card : ℝ) ≤ C ∧ V ⊆ F ∧
        (∀ θ ∈ unitCell, sites bnd L θ ⊆ F) ∧
        (∀ m (u v : d → ℝ), ‖u‖ ≤ 3 → ‖v‖ ≤ 3 →
          latticeCast m+u ∈ L • D → latticeCast m+v ∉ L • D → m ∈ V) := by
  obtain ⟨C,hC,H⟩ := common_exact D bnd smooth
  refine ⟨C,hC,?_⟩
  intro L p
  obtain ⟨V,F,b,sub,_,samples,exactly⟩ := H L p
  exact ⟨V,F,b,sub,samples,fun m u v hu hv hi ho =>
    (exactly m).mpr ⟨u,v,hu,hv,hi,ho⟩⟩

/-- The number of unstable sites is bounded on the area scale. -/
theorem exists_active (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ V : Finset (d → ℤ), areaInv d L*(V.card : ℝ) ≤ C ∧
        ∀ m (u v : d → ℝ), ‖u‖ ≤ 3 → ‖v‖ ≤ 3 →
          latticeCast m+u ∈ L • D → latticeCast m+v ∉ L • D → m ∈ V := by
  obtain ⟨C,hC,H⟩ := common D bnd smooth
  exact ⟨C,hC,fun L p => by
    obtain ⟨V,_,b,_,_,active⟩ := H L p
    exact ⟨V,b,active⟩⟩

#print axioms unit_bound
#print axioms common_exact
#print axioms common
#print axioms exists_active

end Lattice.ActiveTube
