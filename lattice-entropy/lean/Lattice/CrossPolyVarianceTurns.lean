module

public import Lattice.CrossPolyModels
public import Lattice.SamplingPolyEdgeTube

@[expose] public section

noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample Lattice.Sampling
open Lattice.TubeCounting (point cellDiameter)
open Lattice.SamplingPoly

namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d]

omit [Fintype d] in
private theorem point_add (L : ℝ) (n k : d → ℤ) (θ : d → ℝ) :
    point L (n+k) θ = point L n θ + L⁻¹ • vec k := by
  simp only [point,vec,map_add]
  rw [show latticeCast n+latticeCast k+θ = latticeCast n+θ+latticeCast k by abel,
    smul_add,WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_smul]

omit [Fintype d] in
private theorem point_step (L : ℝ) (n h : d → ℤ) (θ : d → ℝ) (m : ℕ) :
    point L (n+m • h) θ = point L n θ + (L⁻¹*(m:ℝ)) • vec h := by
  rw [point_add,TubeCounting.direction_scale,smul_smul]

private theorem point_step_dist {L : ℝ} (hp : 0 < L) (n h : d → ℤ)
    (θ : d → ℝ) (m : ℕ) :
    dist (point L (n+m • h) θ) (point L n θ) = (m:ℝ)*‖vec h‖/L := by
  rw [point_step,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (by positivity)]
  ring

omit [Fintype d] in
private theorem point_between (L : ℝ) (n h : d → ℤ) (θ : d → ℝ) (m : ℕ) :
    point L (n+m • h) θ = point L n θ +
      ((m:ℝ)/(m+1)) • (point L (n+(m+1) • h) θ-point L n θ) := by
  rw [point_step,point_step,add_sub_cancel_left,smul_smul,Nat.cast_succ]
  congr 2
  field_simp

set_option maxHeartbeats 2000000 in
/-- Alternating triples lie near two distinct planes. Counting their
entire unit cells yields a bound that vanishes on the normalized area
scale. -/
theorem uniform_turns (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D)
    : ∃ K : ℝ, 0 ≤ K ∧ ∀ (h : d → ℤ) (m : ℕ) (L : ℝ), 1 ≤ L →
      ((m:ℝ)+1)*‖vec h‖ ≤ 3*L → ∀ θ ∈ unitCell,
      areaInv d L * ((turns (sites bnd L θ) (m • h) h).card : ℝ) ≤
        K*((m+1:ℝ)*‖vec h‖+1+cellDiameter d)^2/L := by
  obtain ⟨F,hF,H,distinct⟩ := flat.distinct_cover
  obtain ⟨R,hR⟩ := (Atoms.bounded bnd).exists_norm_le
  let B := R+4+cellDiameter d
  obtain ⟨K,hK,hquad⟩ := edges_quadratic F hF distinct B
  refine ⟨K,hK,?_⟩
  intro h m L p hm θ hθ
  let r₀ := (m+1:ℝ)*‖vec h‖+1
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  let r := r₀+cellDiameter d
  have hr : 0 < r := add_pos hr₀ TubeCounting.cellDiameter_pos
  have hp := zero_lt_one.trans_le p
  let A := sites bnd L θ
  have hcover : ∀ n ∈ turns A (m • h) h, ∀ ψ ∈ unitCell,
      latticeCast n+ψ ∈ edgeTube F B r L := by
    intro n hn ψ hψ
    let x := point L n θ
    let y := point L (n+m • h) θ
    let z := point L (n+(m+1) • h) θ
    let w := point L n ψ
    have hxy : dist y x < r₀/L := by
      rw [show dist y x = (m:ℝ)*‖vec h‖/L from point_step_dist hp n h θ m]
      apply (div_lt_div_iff_of_pos_right hp).mpr
      dsimp [r₀]
      nlinarith [norm_nonneg (vec h)]
    have hxz : dist z x < r₀/L := by
      rw [show dist z x = ((m+1:ℕ):ℝ)*‖vec h‖/L from point_step_dist hp n h θ (m+1)]
      apply (div_lt_div_iff_of_pos_right hp).mpr
      rw [Nat.cast_succ]
      dsimp [r₀]
      linarith
    have hθmem (k : d → ℤ) : k ∈ A ↔ point L k θ ∈ region D :=
      (sampled bnd L θ hθ k).trans (TubeCounting.point_mem hp k θ).symm
    have halt : (x ∈ region D ∧ y ∉ region D ∧ z ∈ region D) ∨
        (x ∉ region D ∧ y ∈ region D ∧ z ∉ region D) := by
      have hmem := (mem_turns A (m • h) h n).mp hn
      have eq : n+m • h+h = n+(m+1) • h := by rw [succ_nsmul,add_assoc]
      change (n ∈ A ∧ n+m • h ∉ A ∧ n+m • h+h ∈ A) ∨
        (n ∉ A ∧ n+m • h ∈ A ∧ n+m • h+h ∉ A) at hmem
      rw [eq, hθmem n, hθmem (n+m • h), hθmem (n+(m+1) • h)] at hmem
      exact hmem
    have ht : ((m:ℝ)/(m+1)) ∈ Icc (0:ℝ) 1 := by
      refine ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
    obtain ⟨f,hf,g,hg,hfg,hfn,hgn⟩ := alternating_near_two (Atoms.opened op)
      regular hF H (div_pos hr₀ hp)
      (mem_ball.mpr hxy) (mem_ball.mpr hxz) ht (point_between L n h θ m) halt
    have hwx : dist w x ≤ cellDiameter d/L := TubeCounting.point_dist hp n ψ θ hψ hθ
    have hxbound : ‖x‖ ≤ R+r₀/L := by
      rcases halt with ⟨hx,_,_⟩|⟨_,hy,_⟩
      · exact (hR _ hx).trans (le_add_of_nonneg_right (div_nonneg hr₀.le hp.le))
      · have tri := dist_triangle x y 0
        rw [dist_zero_right,dist_comm x y,dist_zero_right] at tri
        linarith [hR _ hy]
    have hwb : ‖w‖ ≤ B := by
      have tri := dist_triangle w x (0:E d)
      rw [dist_zero_right,dist_zero_right] at tri
      have hr0le : r₀/L ≤ 4 := by
        apply (div_le_iff₀ hp).mpr
        dsimp [r₀]
        linarith
      have hdle : cellDiameter d/L ≤ cellDiameter d :=
        div_le_self (TubeCounting.cellDiameter_pos (d := d)).le p
      dsimp [B]
      linarith
    have shift_slab (f : Face d) (hf : f ∈ F)
        (hfn : |⟪f.1,x⟫_ℝ-f.2| ≤ r₀/L) : |⟪f.1,w⟫_ℝ-f.2| ≤ r/L := by
      have eq : ⟪f.1,w⟫_ℝ-f.2 = ⟪f.1,w-x⟫_ℝ + (⟪f.1,x⟫_ℝ-f.2) := by
        rw [inner_sub_right]; ring
      rw [eq]
      apply (abs_add_le _ _).trans
      have hmove := abs_real_inner_le_norm f.1 (w-x)
      rw [hF f hf,one_mul,← dist_eq_norm] at hmove
      dsimp [r]
      rw [add_div]
      exact add_le_add (hmove.trans hwx) hfn |>.trans_eq (add_comm _ _)
    have hwm : w ∈ edges F B (r/L) := by
      refine mem_iUnion.mpr ⟨(f,g),mem_iUnion.mpr ⟨?_,?_⟩⟩
      · rw [pairs,Finset.mem_filter,Finset.mem_product]
        exact ⟨⟨hf,hg⟩,hfg⟩
      · exact ⟨by rw [mem_closedBall,dist_zero_right]; exact hwb,
          shift_slab f hf hfn,shift_slab g hg hgn⟩
    rw [edgeTube,mem_smul_set_iff_inv_smul_mem₀ hp.ne']
    exact hwm
  have card := TubeCounting.card_le_volume (edgeTube F B r L)
    (edgeTube_measurable F B r hp) (edgeTube_finite F B r hp) (turns A (m • h) h) hcover
  have nn : 0 ≤ areaInv d L := by unfold areaInv; positivity
  exact (mul_le_mul_of_nonneg_left card nn).trans (normalized_edges hquad hr hp)

#print axioms uniform_turns

end Lattice.CrossPoly
