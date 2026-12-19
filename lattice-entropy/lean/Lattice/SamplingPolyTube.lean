module

public import Lattice.ActiveTube
public import Continuum.TubeCuts

@[expose] public section

noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.ConvexSample Lattice.Rescale Lattice.Sampling
open Continuum.GraphTube (Thin tube)
open Continuum.TubeCuts (affine)

namespace Lattice.SamplingPoly

abbrev E (d : Type*) := EuclideanSpace ℝ d

variable {d : Type*} [Fintype d]

/-- A finite collection of affine hyperplanes covers the entire frontier.
The hyperplanes need not be facets of a convex body. -/
def FlatBoundary (S : Set (E d)) : Prop :=
  ∃ F : Finset (E d × ℝ), (∀ f ∈ F, ‖f.1‖ = 1) ∧
    ∀ x ∈ frontier S, ∃ f ∈ F, ⟪f.1,x⟫_ℝ = f.2

theorem FlatBoundary.below {ν : E d} (hν : ‖ν‖ = 1) (s : ℝ) :
    FlatBoundary {x : E d | ⟪ν,x⟫_ℝ < s} := by
  refine ⟨{(ν,s)}, ?_, ?_⟩
  · intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact hν
  · intro x hx
    refine ⟨(ν,s),Finset.mem_singleton_self _,?_⟩
    exact frontier_lt_subset_eq (by fun_prop : Continuous fun x : E d => ⟪ν,x⟫_ℝ)
      continuous_const hx

theorem FlatBoundary.whole : FlatBoundary (univ : Set (E d)) :=
  ⟨∅,by simp,by simp⟩

theorem FlatBoundary.empty : FlatBoundary (∅ : Set (E d)) :=
  ⟨∅,by simp,by simp⟩

theorem FlatBoundary.compl {S : Set (E d)} (h : FlatBoundary S) :
    FlatBoundary Sᶜ := by rwa [FlatBoundary,frontier_compl]

private theorem FlatBoundary.combine {S T U : Set (E d)}
    (hS : FlatBoundary S) (hT : FlatBoundary T)
    (h : frontier U ⊆ frontier S ∪ frontier T) : FlatBoundary U := by
  obtain ⟨F,hF,H⟩ := hS
  obtain ⟨G,hG,J⟩ := hT
  refine ⟨F ∪ G, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_union.mp hf with hf|hf
    · exact hF f hf
    · exact hG f hf
  · intro x hx
    rcases h hx with hs|ht
    · obtain ⟨f,hf,hx⟩ := H x hs
      exact ⟨f,Finset.mem_union_left G hf,hx⟩
    · obtain ⟨g,hg,hx⟩ := J x ht
      exact ⟨g,Finset.mem_union_right F hg,hx⟩

theorem FlatBoundary.inter {S T : Set (E d)} (hS : FlatBoundary S)
    (hT : FlatBoundary T) : FlatBoundary (S ∩ T) :=
  hS.combine hT ((frontier_inter_subset _ _).trans (union_subset_union
    inter_subset_left inter_subset_right))

theorem FlatBoundary.union {S T : Set (E d)} (hS : FlatBoundary S)
    (hT : FlatBoundary T) : FlatBoundary (S ∪ T) :=
  hS.combine hT ((frontier_union_subset _ _).trans (union_subset_union
    inter_subset_left inter_subset_right))

theorem FlatBoundary.biInter {ι : Type*} (F : Finset ι) (S : ι → Set (E d))
    (h : ∀ i ∈ F, FlatBoundary (S i)) : FlatBoundary (⋂ i ∈ F, S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using FlatBoundary.whole (d := d)
  | insert i F hi ih =>
    rw [Finset.set_biInter_insert]
    exact (h i (Finset.mem_insert_self _ _)).inter
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem FlatBoundary.biUnion {ι : Type*} (F : Finset ι) (S : ι → Set (E d))
    (h : ∀ i ∈ F, FlatBoundary (S i)) : FlatBoundary (⋃ i ∈ F, S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using FlatBoundary.empty (d := d)
  | insert i F hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Finite affine covers yield a linear tube-volume bound. -/
theorem FlatBoundary.thin {S : Set (E d)} (flat : FlatBoundary S) (R : ℝ) :
    ∃ K, Thin S R K := by
  obtain ⟨F,hF,H⟩ := flat
  let layer (f : E d × ℝ) (t : ℝ) :=
    closedBall (0 : E d) R ∩ {x | |⟪f.1,x⟫_ℝ - f.2| ≤ t}
  let K := Continuum.HeightBand.cost (E d) R
  have hK : 0 ≤ K := by dsimp [K,Continuum.HeightBand.cost]; positivity
  refine ⟨(F.card : ℝ)*K, mul_nonneg (Nat.cast_nonneg _) hK,?_⟩
  intro t ht
  have hcover : tube S R t ⊆ ⋃ f ∈ F, layer f t := by
    intro x hx
    obtain ⟨hxr,y,hy,hxy⟩ := hx
    obtain ⟨f,hf,heq⟩ := H y hy
    refine mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,?_⟩⟩
    refine ⟨mem_closedBall.mpr ((dist_zero_right _).le.trans hxr),?_⟩
    change |⟪f.1,x⟫_ℝ-f.2| ≤ t
    rw [← heq, ← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hF f hf,one_mul,← dist_eq_norm]; exact hxy)
  have hfin : volume (⋃ f ∈ F, layer f t) ≠ ⊤ := by
    apply measure_ne_top_of_subset _ (s := closedBall (0 : E d) R) measure_closedBall_lt_top.ne
    intro x hx
    obtain ⟨f,hf⟩ := mem_iUnion.mp hx
    exact (mem_iUnion.mp hf).2.1
  calc
    _ ≤ (volume (⋃ f ∈ F, layer f t)).toReal := measureReal_mono hcover hfin
    _ ≤ ∑ f ∈ F, (volume (layer f t)).toReal := measureReal_biUnion_finset_le F _
    _ ≤ ∑ _f ∈ F, K*t := by
      apply Finset.sum_le_sum
      intro f hf
      exact Continuum.HeightBand.bound (affine (hF f hf) f.2) ht.le R
    _ = (F.card : ℝ)*K*t := by simp [mul_assoc]

/-- Every polyhedral region with this finite cover has a common finite
switching set of uniformly bounded normalized cardinality. -/
theorem common_exact (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ V F : Finset (d → ℤ),
        areaInv d L*(V.card : ℝ) ≤ C ∧ V ⊆ F ∧
        (∀ m u, ‖u‖ ≤ 3 → latticeCast m+u ∈ L • D → m ∈ F) ∧
        (∀ θ ∈ unitCell, sites bnd L θ ⊆ F) ∧
        (∀ m, m ∈ V ↔ ActiveTube.unstable (L • D) m) := by
  obtain ⟨R,rad⟩ := (Atoms.bounded bnd).exists_norm_le
  obtain ⟨K,thin⟩ := flat.thin (R+ActiveTube.reach d)
  refine ⟨2*ActiveTube.reach d*K, mul_nonneg (mul_nonneg (by norm_num)
    (ActiveTube.reach_pos d).le) thin.1,?_⟩
  intro L p
  have pos := zero_lt_one.trans_le p
  obtain ⟨F,hF⟩ := ActiveTube.candidate_set (L • D) (bnd.smul₀ L)
  let V := F.filter (ActiveTube.unstable (L • D))
  have memV (m : d → ℤ) : m ∈ V ↔ ActiveTube.unstable (L • D) m := by
    change m ∈ F.filter (ActiveTube.unstable (L • D)) ↔ _
    rw [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · rintro ⟨u,v,hu,hv,hi,ho⟩
      exact ⟨hF m u hu hi,⟨u,v,hu,hv,hi,ho⟩⟩
  have card := TubeCounting.card_le_volume (ActiveTube.enlargedTube D R L)
    (ActiveTube.tube_measurable D R pos) (ActiveTube.tube_finite D R pos) V (fun m hm ψ hψ => by
      obtain ⟨u,v,hu,hv,hi,ho⟩ := (memV m).mp hm
      exact ActiveTube.cover D R rad p m u v ψ hu hv hψ hi ho)
  have area : 0 ≤ areaInv d L := by unfold areaInv; positivity
  refine ⟨V,F,(mul_le_mul_of_nonneg_left card area).trans
    (ActiveTube.normalized_volume D thin p),Finset.filter_subset _ _,hF,?_,memV⟩
  intro θ hθ m hm
  exact hF m θ ((ActiveTube.unit_bound θ hθ).trans (by norm_num))
    ((sampled bnd L θ hθ m).mp hm)

/-- The single constant controls the exit-count error for every
displacement and shift at all dilations. -/
theorem flat_bound (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ h : d → ℤ,
      |crossingDefect (L • D) (sites bnd L θ) (areaInv d L) h| ≤ C := by
  obtain ⟨C,hC,H⟩ := common_exact D bnd flat
  refine ⟨C,hC,?_⟩
  intro L p θ hθ h
  obtain ⟨V,F,hcard,_,_,_,memV⟩ := H L p
  have hp := zero_lt_one.trans_le p
  have change (u : d → ℝ) (hu : u ∈ unitCell) :
      (sites bnd L θ \ sites bnd L u).card +
        (sites bnd L u \ sites bnd L θ).card ≤ V.card := by
    have d : Disjoint (sites bnd L θ \ sites bnd L u) (sites bnd L u \ sites bnd L θ) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    rw [← Finset.card_union_of_disjoint d]
    apply Finset.card_le_card
    intro m hm
    apply (memV m).mpr
    rcases Finset.mem_union.mp hm with hm|hm
    · obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hm
      exact ⟨θ,u,(ActiveTube.unit_bound θ hθ).trans (by norm_num),
        (ActiveTube.unit_bound u hu).trans (by norm_num),
        (sampled bnd L θ hθ m).mp hin,fun h => hout ((sampled bnd L u hu m).mpr h)⟩
    · obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hm
      exact ⟨u,θ,(ActiveTube.unit_bound u hu).trans (by norm_num),
        (ActiveTube.unit_bound θ hθ).trans (by norm_num),
        (sampled bnd L u hu m).mp hin,fun h => hout ((sampled bnd L θ hθ m).mpr h)⟩
  have err := BoundarySites.displacement_bound (L • D) (op.smul₀ hp.ne').measurableSet
    (sites bnd L) (sampled bnd L) (sites bnd L θ) V.card change h
  have hn : 0 ≤ areaInv d L := by unfold areaInv; positivity
  rw [crossingDefect,abs_mul,abs_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left err hn).trans hcard

#print axioms common_exact
#print axioms flat_bound

end Lattice.SamplingPoly
