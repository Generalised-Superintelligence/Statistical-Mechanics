module

public import Lattice.PlaneLimitBase

/-!
# Uniform scaled linearization

Strict differentiation controls changes of a defining function between
two nearby points, including when its base point approaches the boundary
more slowly than the lattice spacing. The resulting estimate is uniform
over bounded lattice displacements.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace Lattice.PlaneLimit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem near_uniform {L : ℕ → ℝ} {x : V} {baseSeq : ℕ → V}
    (hL : Tendsto L atTop atTop) (hx : Tendsto baseSeq atTop (𝓝 x))
    {R δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ v : V, ‖v‖ ≤ R →
      dist (baseSeq n+(L n)⁻¹ • v) x < δ := by
  have hinv : Tendsto (fun n => ‖(L n)⁻¹‖ * R) atTop (𝓝 0) := by
    simpa only [norm_zero,zero_mul,Function.comp_apply] using
      ((_root_.tendsto_inv_atTop_zero.comp hL).norm).mul_const R
  filter_upwards [Metric.tendsto_nhds.mp hx (δ/2) (by positivity),
    Metric.tendsto_nhds.mp hinv (δ/2) (by positivity)] with n hn hm
  intro v hv
  rw [Real.dist_eq,sub_zero] at hm
  calc
    dist (baseSeq n+(L n)⁻¹ • v) x ≤
        dist (baseSeq n+(L n)⁻¹ • v) (baseSeq n)+dist (baseSeq n) x :=
      dist_triangle _ _ _
    _ = ‖(L n)⁻¹ • v‖+dist (baseSeq n) x := by rw [dist_eq_norm (baseSeq n+_) _,add_sub_cancel_left]
    _ ≤ ‖(L n)⁻¹‖*R+dist (baseSeq n) x := by
      rw [norm_smul]
      linarith [mul_le_mul_of_nonneg_left hv (norm_nonneg ((L n)⁻¹))]
    _ < δ := by linarith [le_abs_self (‖(L n)⁻¹‖*R)]

theorem side_uniform {D : Set V} {F : V → ℝ} {x : V} {baseSeq : ℕ → V}
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hx : Tendsto baseSeq atTop (𝓝 x))
    (hside : ∀ᶠ y in 𝓝 x, (y ∈ D ↔ F y < 0)) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ v : V, ‖v‖ ≤ R →
      (baseSeq n+(L n)⁻¹ • v ∈ D ↔ F (baseSeq n+(L n)⁻¹ • v) < 0) := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hside
  filter_upwards [near_uniform (R := R) hL hx hδ] with n hn
  intro v hv
  exact hball (mem_ball.mpr (hn v hv))

theorem linear_uniform {F : V → ℝ} {g : V →L[ℝ] ℝ} {x : V}
    (hd : HasStrictFDerivAt F g x) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {baseSeq : ℕ → V} (hx : Tendsto baseSeq atTop (𝓝 x))
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : V, ‖v‖ ≤ R →
      |L n*(F (baseSeq n+(L n)⁻¹ • v)-F (baseSeq n))-g v| ≤ ε := by
  let η := ε/(R+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hd.isLittleO.def hη)
  filter_upwards [Metric.tendsto_nhds.mp hx δ hδ,
    near_uniform (R := R) hL hx hδ,
    hL.eventually (eventually_gt_atTop (0:ℝ))] with n hb hn hp
  intro v hv
  let y := baseSeq n+(L n)⁻¹ • v
  have hpair : (y,baseSeq n) ∈ ball (x,x) δ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hn v hv,hb⟩
  have h : ‖F y-F (baseSeq n)-g (y-baseSeq n)‖ ≤ η*‖y-baseSeq n‖ := hball hpair
  have hy : y-baseSeq n = (L n)⁻¹ • v := by dsimp [y]; abel
  rw [hy,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have e : L n*(F y-F (baseSeq n)-(L n)⁻¹*g v) =
      L n*(F y-F (baseSeq n))-g v := by
    rw [mul_sub,← mul_assoc (L n),mul_inv_cancel₀ hp.ne',one_mul]
  change |L n*(F y-F (baseSeq n))-g v| ≤ ε
  rw [← e,abs_mul,abs_of_pos hp]
  calc
    L n*|F y-F (baseSeq n)-(L n)⁻¹*g v| ≤
        L n*(η*(|(L n)⁻¹| * ‖v‖)) := mul_le_mul_of_nonneg_left h hp.le
    _ = η*‖v‖ := by
      rw [abs_of_pos (inv_pos.mpr hp)]
      field_simp
    _ ≤ η*R := mul_le_mul_of_nonneg_left hv hη.le
    _ ≤ ε := by
      unfold η
      rw [mul_comm,← mul_div_assoc]
      exact (div_le_iff₀ (by linarith : 0 < R+1)).2 (by nlinarith)

#print axioms linear_uniform

end Lattice.PlaneLimit
