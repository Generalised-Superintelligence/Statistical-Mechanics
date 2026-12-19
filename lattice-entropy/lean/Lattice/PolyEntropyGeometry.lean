module

public import Lattice.SamplingPoly
public import Lattice.EntropySampling
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.TubeCounting (point cellDiameter)
open Lattice.SamplingPoly (E Face hyperplane)
open Lattice.SamplingFloor Lattice.EditWindows Lattice.TiedLayer

namespace Lattice.PolyEntropy

variable {d : Type*} [Fintype d]

/-- If no boundary plane meets a convex window, it belongs entirely
to the region or entirely to its complement. -/
private theorem no_boundary_convex {S U : Set (E d)} (op : IsOpen S)
    (cv : Convex ℝ U) (dis : Disjoint U (frontier S)) :
    Convex ℝ (U ∩ S) ∧ Convex ℝ (U ∩ Sᶜ) := by
  by_cases h : (U ∩ S).Nonempty
  · have sep : Disjoint S (closure S)ᶜ :=
      disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)
    have sub : U ⊆ S ∪ (closure S)ᶜ := by
      intro x hx
      by_cases hc : x ∈ closure S
      · left
        rw [closure_eq_interior_union_frontier,op.interior_eq] at hc
        exact hc.resolve_right (disjoint_left.mp dis hx)
      · right
        exact hc
    have all : U ⊆ S :=
      cv.isPreconnected.subset_left_of_subset_union op isClosed_closure.isOpen_compl sep sub h
    have hempty : U ∩ Sᶜ = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hx => hx.2 (all hx.1))
    rw [inter_eq_left.mpr all,hempty]
    exact ⟨cv,convex_empty (𝕜 := ℝ)⟩
  · have hempty : U ∩ S = ∅ := by exact Set.not_nonempty_iff_eq_empty.mp h
    have all : U ⊆ Sᶜ := fun x hx hs => h ⟨x,hx,hs⟩
    rw [hempty,inter_eq_left.mpr all]
    exact ⟨convex_empty (𝕜 := ℝ),cv⟩

/-- Whenever both sides of a region are convex inside an open ball,
one strict linear inequality describes membership there. -/
private theorem local_separating {S U : Set (E d)} (op : IsOpen S) (oU : IsOpen U)
    (cv : Convex ℝ (U ∩ S)) (cv' : Convex ℝ (U ∩ Sᶜ)) :
    ∃ (g : (E d) →L[ℝ] ℝ) (c : ℝ), ∀ x ∈ U, x ∈ S ↔ g x < c := by
  have dis : Disjoint (U ∩ S) (U ∩ Sᶜ) :=
    disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  obtain ⟨g,c,lo,hi⟩ := geometric_hahn_banach_open cv (oU.inter op) cv' dis
  refine ⟨g,c,fun x hx => ⟨fun hm => lo x ⟨hx,hm⟩,?_⟩⟩
  intro h
  by_contra hn
  exact (not_lt_of_ge (hi x ⟨hx,hn⟩)) h

private def latticeForm (g : E d →L[ℝ] ℝ) : (d → ℤ) →+ ℝ where
  toFun m := g (vec m)
  map_zero' := by simp [vec]
  map_add' a b := by
    simp only [vec,map_add,WithLp.toLp_add]

omit [Fintype d] in
private theorem height_formula (g : E d →L[ℝ] ℝ) {L : ℝ} (hL : 0 < L)
    (m : d → ℤ) (u : d → ℝ) (c : ℝ) :
    g (point L m u) < c ↔ latticeForm g m < L*c - g (WithLp.toLp 2 u) := by
  have eq : g (point L m u) = L⁻¹ * (latticeForm g m + g (WithLp.toLp 2 u)) := by
    simp only [point,WithLp.toLp_smul,map_smul,smul_eq_mul,WithLp.toLp_add,map_add]
    rfl
  rw [eq,inv_mul_lt_iff₀ hL,lt_sub_iff_add_lt]

/-- An exact observable cut of all shifts within a window. Unlike a
curved boundary, a strict flat cut has no occupied threshold layer. -/
private theorem planar_from_local {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    (op : IsOpen D) {L : ℝ} (hL : 0 < L)
    (B V : Finset (d → ℤ)) (z : d → ℤ) (θ : d → ℝ) (hθ : θ ∈ unitCell) (δ : ℝ)
    (hδ : 0 ≤ δ) {U : Set (E d)} (oU : IsOpen U)
    (near : ∀ b ∈ B, ∀ u ∈ unitCell, point L (z+b) u ∈ U)
    (cv : Convex ℝ (U ∩ region D)) (cv' : Convex ℝ (U ∩ (region D)ᶜ)) :
    WindowMean.Planar (sites bnd L) B V z θ δ := by
  intro _
  obtain ⟨g,c,cut⟩ := local_separating (Atoms.opened op) oU cv cv'
  let φ := latticeForm g
  let t := fun (u : d → ℝ) => L*c - g (WithLp.toLp 2 u)
  have mem_iff (u : d → ℝ) (hu : u ∈ unitCell) (m : d → ℤ) (hb : m-z ∈ B) :
      m ∈ sites bnd L u ↔ φ m < t u := by
    have h := near (m-z) hb u hu
    rw [show z+(m-z) = m by abel] at h
    exact (sampled bnd L u hu m).trans
      ((TubeCounting.point_mem hL m u).symm.trans
        ((cut _ h).trans (height_formula g hL m u c)))
  have one (u : d → ℝ) (hu : u ∈ unitCell) :
      Cut B z φ (t u) (crop B z (sites bnd L u)) ∧
      level φ (t u) (crop B z (sites bnd L u)) = ∅ := by
    constructor
    · constructor
      · intro m hm
        exact (Finset.mem_filter.mp hm).2
      · intro m hb hm
        exact Finset.mem_filter.mpr ⟨(mem_iff u hu m hb).mpr hm,hb⟩
      · intro m hm
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hm
        exact ((mem_iff u hu m hb).mp ha).le
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hc,heq⟩ := Finset.mem_filter.mp hm
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hc
      exact ((mem_iff u hu m hb).mp ha).ne heq
  refine ⟨φ,t θ,(one θ hθ).1,?_,∅,MeasurableSet.empty,by simp,by simpa,?_⟩
  · rw [(one θ hθ).2]
    exact Finset.empty_subset V
  · intro u hu _
    exact ⟨t u,(one u hu).1,(one u hu).2⟩

/-- Width of a window measured from its lattice anchor. -/
def windowRadius (B : Finset (d → ℤ)) : ℝ :=
  (∑ b ∈ B, ‖vec b‖) + cellDiameter d + 1

theorem windowRadius_pos (B : Finset (d → ℤ)) : 0 < windowRadius B := by
  unfold windowRadius
  have h := Finset.sum_nonneg (s := B) (fun b _ => norm_nonneg (vec b))
  positivity [TubeCounting.cellDiameter_pos (d := d)]

omit [Fintype d] in
theorem zero_cell : (0 : d → ℝ) ∈ unitCell := by
  intro i _
  exact ⟨le_rfl,zero_lt_one⟩

theorem anchor_dist {L : ℝ} (hL : 0 < L) (z b : d → ℤ) (u : d → ℝ) :
    dist (point L (z+b) u) (point L z u) = ‖vec b‖/L := by
  have eq : point L (z+b) u = point L z u + L⁻¹ • vec b := by
    simp only [point,vec,map_add]
    rw [show latticeCast z+latticeCast b+u = latticeCast z+u+latticeCast b by abel,
      smul_add,WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_smul]
  rw [eq,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (by positivity)]
  ring

theorem window_near (B : Finset (d → ℤ)) {L : ℝ} (hL : 0 < L) (z : d → ℤ)
    (b : d → ℤ) (hb : b ∈ B) (u : d → ℝ) (hu : u ∈ unitCell) :
    point L (z+b) u ∈ ball (point L z 0) (windowRadius B/L) := by
  have hdist := dist_triangle (point L (z+b) u) (point L z u) (point L z 0)
  rw [anchor_dist hL] at hdist
  have hshift := TubeCounting.point_dist hL z u 0 hu zero_cell
  rw [mem_ball]
  apply lt_of_le_of_lt hdist
  apply lt_of_le_of_lt (add_le_add le_rfl hshift)
  rw [← add_div]
  apply (div_lt_div_iff_of_pos_right hL).mpr
  have hsum := Finset.single_le_sum (f := fun b => ‖vec b‖) (fun _ _ => norm_nonneg _) hb
  unfold windowRadius
  linarith

/-- A center is exceptional only when two distinct face planes can
meet its translated window. -/
def nearPlane (B : Finset (d → ℤ)) (L : ℝ) (z : d → ℤ)
    (f : Face d) : Prop :=
  |⟪f.1,point L z 0⟫_ℝ-f.2| ≤ windowRadius B/L

def badCenters (F : Finset (Face d)) (B V : Finset (d → ℤ)) (L : ℝ) :
    Finset (d → ℤ) :=
  (centers B V).filter fun z =>
    ∃ f ∈ F, ∃ g ∈ F, f ≠ g ∧ nearPlane B L z f ∧ nearPlane B L z g

private theorem near_of_boundary {D : Set (d → ℝ)} {F : Finset (Face d)}
    (B : Finset (d → ℤ)) (L : ℝ) (z : d → ℤ)
    (hF : ∀ f ∈ F, ‖f.1‖ = 1)
    (cover : ∀ x ∈ frontier (region D), ∃ f ∈ F, x ∈ hyperplane f)
    (x : E d) (hx : x ∈ ball (point L z 0) (windowRadius B/L))
    (hfront : x ∈ frontier (region D)) :
    ∃ f ∈ F, nearPlane B L z f ∧ x ∈ hyperplane f := by
  obtain ⟨f,hf,hp⟩ := cover x hfront
  refine ⟨f,hf,?_,hp⟩
  change ⟪f.1,x⟫_ℝ = f.2 at hp
  unfold nearPlane
  rw [← hp,← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [hF f hf,one_mul,← dist_eq_norm,dist_comm]
    exact (mem_ball.mp hx).le)

set_option maxHeartbeats 1000000 in
/-- Away from bad centers, all shifts have exactly the same local
halfspace orientation with no occupied ties. -/
theorem good_centers {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D) (op : IsOpen D)
    (regular : interior (closure (region D)) = region D)
    {F : Finset (Face d)} (hF : ∀ f ∈ F, ‖f.1‖ = 1)
    (cover : ∀ x ∈ frontier (region D), ∃ f ∈ F, x ∈ hyperplane f)
    (B V : Finset (d → ℤ)) {L : ℝ} (hL : 0 < L)
    (v : ∀ x, x ∈ V ↔ ActiveTube.unstable (L • D) x)
    {θ : d → ℝ} (ht : θ ∈ unitCell) {δ : ℝ} (hδ : 0 ≤ δ)
    (z : d → ℤ) (hz : z ∉ badCenters F B V L) :
    WindowMean.Planar (sites bnd L) B V z θ δ := by
  let U := ball (point L z 0) (windowRadius B/L)
  have cv : Convex ℝ U := convex_ball _ _
  by_cases active : z ∈ centers B V
  · have only : ¬ ∃ f ∈ F, ∃ g ∈ F, f ≠ g ∧ nearPlane B L z f ∧ nearPlane B L z g :=
      fun he => hz (Finset.mem_filter.mpr ⟨active,he⟩)
    by_cases hex : ∃ f ∈ F, nearPlane B L z f
    · obtain ⟨f,hf,hfn⟩ := hex
      have single : ∀ x ∈ U, x ∈ frontier (region D) → ⟪f.1,x⟫_ℝ = f.2 := by
        intro x hx hfront
        obtain ⟨g,hg,hgn,hxp⟩ := near_of_boundary B L z hF cover x hx hfront
        have eq : f = g := by
          by_contra hne
          exact only ⟨f,hf,g,hg,hne,hfn,hgn⟩
        rw [eq]
        exact hxp
      obtain ⟨a,c⟩ := SamplingPoly.local_convex (Atoms.opened op) regular (hF f hf) single
      exact planar_from_local bnd op hL B V z θ ht δ hδ isOpen_ball
        (window_near B hL z) a c
    · have dis : Disjoint U (frontier (region D)) := by
        rw [disjoint_left]
        intro x hx hfront
        obtain ⟨f,hf,hfn,_⟩ := near_of_boundary B L z hF cover x hx hfront
        exact hex ⟨f,hf,hfn⟩
      obtain ⟨a,c⟩ := no_boundary_convex (Atoms.opened op) cv dis
      exact planar_from_local bnd op hL B V z θ ht δ hδ isOpen_ball
        (window_near B hL z) a c
  · rintro ⟨u,hu,hne⟩
    exfalso
    apply hne
    ext m
    simp only [crop,Finset.mem_filter]
    by_cases hm : m-z ∈ B
    · have hn : m ∉ V := by
        intro hmV
        have hcov := covered B V m hmV (m-z) hm
        rw [sub_sub_cancel] at hcov
        exact active hcov
      have heq := changes_on (bnd := bnd) v ht hu m hn
      simp [hm,heq]
    · simp [hm]

#print axioms good_centers

end Lattice.PolyEntropy
