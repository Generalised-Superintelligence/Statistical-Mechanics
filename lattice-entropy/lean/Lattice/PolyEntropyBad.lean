module

public import Lattice.PolyEntropyGeometry

@[expose] public section

noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.TubeCounting (point cellDiameter)
open Lattice.SamplingPoly
open Lattice.EditWindows

namespace Lattice.PolyEntropy

variable {d : Type*} [Fintype d]

set_option maxHeartbeats 1000000 in
/-- The number of exceptional centers is O(L^(d-2)) when normalized
by the area of the lattice sample. The bound includes all shifts. -/
theorem bad_bound {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D)
    {F : Finset (Face d)} (hF : ∀ f ∈ F, ‖f.1‖ = 1)
    (distinct : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → hyperplane f ≠ hyperplane g)
    (B : Finset (d → ℤ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ V : Finset (d → ℤ), (∀ x, x ∈ V ↔ ActiveTube.unstable (L • D) x) →
      areaInv d L * ((badCenters F B V L).card : ℝ) ≤ K/L := by
  obtain ⟨R,rad⟩ := (Atoms.bounded bnd).exists_norm_le
  let W := ∑ b ∈ B, ‖vec b‖
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let r := windowRadius B + cellDiameter d
  have hr : 0 < r := add_pos (windowRadius_pos B) TubeCounting.cellDiameter_pos
  let R' := R + W + ActiveTube.reach d + cellDiameter d
  obtain ⟨K,hK,hquad⟩ := edges_quadratic F hF distinct R'
  refine ⟨K*r^2,mul_nonneg hK (sq_nonneg _),?_⟩
  intro L p V hV
  have hp : 0 < L := zero_lt_one.trans_le p
  have hcover : ∀ z ∈ badCenters F B V L, ∀ ψ ∈ unitCell,
      latticeCast z+ψ ∈ edgeTube F R' r L := by
    intro z hz ψ hψ
    obtain ⟨cent,⟨f,hf,g,hg,hne,hfn,hgn⟩⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨m,b⟩,hm,eq⟩ := Finset.mem_image.mp cent
    obtain ⟨hmV,hb⟩ := Finset.mem_product.mp hm
    have hmeq : z+b = m := by change m-b = z at eq; rw [← eq,sub_add_cancel]
    obtain ⟨u,v,hu,hv,hin,hout⟩ := (hV m).mp hmV
    let x := point L z 0
    let y := point L m u
    let w := point L z ψ
    have hinside : y ∈ region D := (TubeCounting.point_mem hp m u).mpr hin
    have hshiftu : dist (point L m u) (point L m 0) ≤ ActiveTube.reach d/L :=
      ActiveTube.point_dist hp m u 0 hu (by simp)
    have hstep : dist (point L m 0) x ≤ W/L := by
      dsimp [x]
      rw [← hmeq,anchor_dist hp]
      exact (div_le_div_iff_of_pos_right hp).mpr
        (Finset.single_le_sum (fun _ _ => norm_nonneg _) hb)
    have hxy : dist y x ≤ ActiveTube.reach d/L + W/L :=
      (dist_triangle y (point L m 0) x).trans (add_le_add hshiftu hstep)
    have hwx : dist w x ≤ cellDiameter d/L :=
      TubeCounting.point_dist hp z ψ 0 hψ zero_cell
    have hxnorm : ‖x‖ ≤ R + W + ActiveTube.reach d := by
      have tri := dist_triangle x y (0:E d)
      rw [dist_zero_right,dist_comm x y,dist_zero_right] at tri
      linarith [div_le_self (ActiveTube.reach_pos d).le p,div_le_self hW p,rad y hinside]
    have hwnorm : ‖w‖ ≤ R' := by
      have tri := dist_triangle w x (0:E d)
      rw [dist_zero_right,dist_zero_right] at tri
      dsimp [R']
      linarith [div_le_self (TubeCounting.cellDiameter_pos (d := d)).le p]
    have band (f : Face d) (hf : f ∈ F) (hn : nearPlane B L z f) :
        |⟪f.1,w⟫_ℝ-f.2| ≤ r/L := by
      have eq : ⟪f.1,w⟫_ℝ-f.2 = ⟪f.1,w-x⟫_ℝ + (⟪f.1,x⟫_ℝ-f.2) := by
        rw [inner_sub_right]; ring
      rw [eq]
      apply (abs_add_le _ _).trans
      have h := abs_real_inner_le_norm f.1 (w-x)
      rw [hF f hf,one_mul,← dist_eq_norm] at h
      dsimp [r]
      rw [add_div]
      exact (add_le_add (h.trans hwx) hn).trans_eq (add_comm _ _)
    have hmember : w ∈ edges F R' (r/L) := by
      refine mem_iUnion.mpr ⟨(f,g),mem_iUnion.mpr ⟨?_,?_⟩⟩
      · rw [pairs,Finset.mem_filter,Finset.mem_product]
        exact ⟨⟨hf,hg⟩,hne⟩
      · exact ⟨by rw [mem_closedBall,dist_zero_right]; exact hwnorm,band f hf hfn,band g hg hgn⟩
    rw [edgeTube,mem_smul_set_iff_inv_smul_mem₀ hp.ne']
    exact hmember
  have card := TubeCounting.card_le_volume (edgeTube F R' r L)
    (edgeTube_measurable F R' r hp) (edgeTube_finite F R' r hp)
    (badCenters F B V L) hcover
  exact (mul_le_mul_of_nonneg_left card (ShiftTrace.area_nonnegative p)).trans
    (normalized_edges hquad hr hp)

#print axioms bad_bound

end Lattice.PolyEntropy
