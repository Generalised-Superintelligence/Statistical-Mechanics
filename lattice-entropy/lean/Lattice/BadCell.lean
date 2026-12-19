module

public import Lattice.ConvexSample
public import Lattice.ShiftTraceMean
public import Continuum.BoxTube

/-!
# Local constancy outside the sampled boundary

The smooth boundary has zero volume by the tube estimate. After
translations by the countable lattice this remains a null exceptional
set of shifts. A bounded neighborhood of any shift has only finitely
many candidate lattice sites, so their local membership statements
can be intersected.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Atoms
namespace Lattice.BadCell

variable {d : Type*} [Fintype d]

/-- A common finite set of candidate sites for every shift in a bounded
neighborhood of a specified shift. -/
theorem nearby_candidates (S : Set (d → ℝ)) (bnd : Bornology.IsBounded S) (t : d → ℝ) :
    ∃ F : Finset (d → ℤ), ∀ s ∈ ball t 1, ∀ m : d → ℤ,
      latticeCast m+s ∈ S → m ∈ F := by
  obtain ⟨R,hR⟩ := bnd.exists_norm_le
  let B := max R 0+‖t‖+1
  let M : ℤ := ⌈B⌉
  let F : Finset (d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-M) M)
  refine ⟨F,fun s hs m hm => ?_⟩
  have q := Metric.mem_ball.mp hs
  rw [dist_eq_norm] at q
  have n := norm_add_le (s-t) t
  rw [sub_add_cancel] at n
  have v := norm_sub_le (latticeCast m+s) s
  rw [add_sub_cancel_right] at v
  have w : ‖latticeCast m‖ ≤ B := by
    dsimp [B]
    linarith [hR _ hm,le_max_left R 0]
  change m ∈ Fintype.piFinset (fun _ : d => Finset.Icc (-M) M)
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have e := (norm_le_pi_norm (latticeCast m) i).trans (w.trans (Int.le_ceil B))
  change ‖(m i:ℝ)‖ ≤ (M:ℝ) at e
  rw [Real.norm_eq_abs,abs_le] at e
  exact ⟨by exact_mod_cast e.1,by exact_mod_cast e.2⟩

/-- Every bounded region has an exact finite sample at an arbitrary
real shift, including shifts outside the unit cell. -/
theorem exists_sample (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    {L : ℝ} (_p : 0 < L) (t : d → ℝ) :
    ∃ A : Finset (d → ℤ), ∀ i, i ∈ A ↔ latticeCast i+t ∈ L • D := by
  obtain ⟨F,H⟩ := nearby_candidates (L • D) (bnd.smul₀ L) t
  refine ⟨F.filter (fun m => latticeCast m+t ∈ L • D),fun m => ?_⟩
  rw [Finset.mem_filter]
  exact ⟨fun e => e.2,fun e => ⟨H t (mem_ball_self zero_lt_one) m e,e⟩⟩

theorem frontier_null_scaled (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) {L : ℝ} (p : 0 < L) :
    volume (frontier (L • D)) = 0 := by
  have scale : region (L • D) =
      Continuum.GraphTube.pull (region D) 0 L⁻¹ := by
    ext x
    change x.ofLp ∈ L • D ↔ (0+L⁻¹ • x).ofLp ∈ D
    rw [mem_smul_set_iff_inv_smul_mem₀ p.ne',zero_add,WithLp.ofLp_smul]
  have measure : volume (frontier (region (L • D))) = 0 := by
    apply Continuum.BoxTube.null (Atoms.bounded (bnd.smul₀ L))
    intro R
    obtain ⟨K,hK⟩ := Continuum.GraphTube.uniform (Atoms.bounded bnd) smooth R
    rw [scale]
    exact ⟨K,hK 0 (inv_pos.mpr p)⟩
  have h : region (frontier (L • D)) = frontier (region (L • D)) :=
    ((WithLp.linearEquiv 2 ℝ (d → ℝ)).toContinuousLinearEquiv.toHomeomorph.preimage_frontier _)
  rw [← Atoms.size (isClosed_frontier.measurableSet (s := frontier (L • D))),h]
  exact measure

theorem translated_boundary_ae (S : Set (d → ℝ)) (hS : volume (frontier S) = 0) :
    ∀ᵐ t : d → ℝ, ∀ m : d → ℤ, latticeCast m+t ∉ frontier S := by
  have a : ∀ᵐ x : d → ℝ, x ∉ frontier S := by simpa [ae_iff] using hS
  apply ae_all_iff.mpr
  intro m
  exact (measurePreserving_add_left volume (latticeCast m)).quasiMeasurePreserving.ae a

omit [Fintype d] in
theorem stable_membership (S : Set (d → ℝ)) (op : IsOpen S)
    (t : d → ℝ) (m : d → ℤ) (h : latticeCast m+t ∉ frontier S) :
    ∀ᶠ s in 𝓝 t, (latticeCast m+s ∈ S ↔ latticeCast m+t ∈ S) := by
  have c : Continuous (fun s : d → ℝ => latticeCast m+s) := by fun_prop
  by_cases u : latticeCast m+t ∈ S
  · have z : ∀ᶠ s in 𝓝 t, latticeCast m+s ∈ S := (op.preimage c).mem_nhds u
    exact z.mono fun _ hs => ⟨fun _ => u,fun _ => hs⟩
  · have y : latticeCast m+t ∉ closure S := by
      intro hcl
      apply h
      rw [frontier,op.interior_eq]
      exact ⟨hcl,u⟩
    have z : ∀ᶠ s in 𝓝 t, latticeCast m+s ∉ closure S :=
      (isClosed_closure.isOpen_compl.preimage c).mem_nhds y
    exact z.mono fun _ hs => ⟨fun m => (hs (subset_closure m)).elim,fun m => (u m).elim⟩

/-- For almost every shift in the unit cell, the exact sampled set at
that shift also describes the physical sample throughout a full
neighborhood of the shift. -/
theorem ae_stable (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Continuum.GraphWindow.Smooth (region D)) {L : ℝ} (p : 0 < L) :
    ∀ᵐ t ∂(volume.restrict (unitCell : Set (d → ℝ))),
      ∀ᶠ s in 𝓝 t, ∀ m, m ∈ sites bnd L t ↔ latticeCast m+s ∈ L • D := by
  have a := ae_restrict_of_ae (s := (unitCell : Set (d → ℝ)))
    (translated_boundary_ae (L • D) (frontier_null_scaled D bnd smooth p))
  filter_upwards [a,ae_restrict_mem ShiftTrace.cell_measurable] with t h ht
  obtain ⟨F,H⟩ := nearby_candidates (L • D) (bnd.smul₀ L) t
  have e : ∀ᶠ s in 𝓝 t, ∀ m ∈ F, latticeCast m+s ∈ L • D ↔ latticeCast m+t ∈ L • D :=
    (Finset.eventually_all F).mpr (fun m _ => stable_membership (L • D)
      (op.smul₀ p.ne') t m (h m))
  filter_upwards [e,ball_mem_nhds t (show (0:ℝ) < 1 from zero_lt_one)] with s hs hb
  intro m
  constructor
  · intro hm
    have mt := (sampled bnd L t ht m).mp hm
    exact (hs m (H t (mem_ball_self zero_lt_one) m mt)).mpr mt
  · intro hm
    exact (sampled bnd L t ht m).mpr ((hs m (H s hb m hm)).mp hm)

#print axioms exists_sample
#print axioms ae_stable

end Lattice.BadCell
