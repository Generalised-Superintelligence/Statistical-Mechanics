module

public import Lattice.PlaneLimitLinear

/-!
# Affine limits of active lattice windows

The two samplings of an active site bound the rescaled value of the
defining function at the window center. A further subsequence fixes
that scalar value. The uniform linearization then gives strict
membership and nonmembership tests on both sides of one affine plane.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical Pointwise
open Lattice.Crystal
namespace Lattice.PlaneLimit

section Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem height_bound {D : Set V} {F : V → ℝ} {g : V →L[ℝ] ℝ}
    {x : V} (hd : HasStrictFDerivAt F g x)
    (hside : ∀ᶠ y in 𝓝 x, (y ∈ D ↔ F y < 0))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {p : ℕ → V}
    (hp : Tendsto p atTop (𝓝 x)) {R : ℝ} (hR : 0 ≤ R)
    {v w : ℕ → V} (hv : ∀ n, ‖v n‖ ≤ R) (hw : ∀ n, ‖w n‖ ≤ R)
    (hin : ∀ᶠ n in atTop, p n + (L n)⁻¹ • v n ∈ D)
    (hout : ∀ᶠ n in atTop, p n + (L n)⁻¹ • w n ∉ D) :
    ∀ᶠ n in atTop, L n*F (p n) ∈ Icc (-(‖g‖*R+1)) (‖g‖*R+1) := by
  filter_upwards [side_uniform hL hp hside R,
    linear_uniform hd hL hp hR (by norm_num : 0 < (1:ℝ)),
    hL.eventually (eventually_gt_atTop (0:ℝ)), hin, hout] with n hs he hn hi ho
  have hiF := (hs (v n) (hv n)).mp hi
  have hoF : 0 ≤ F (p n+(L n)⁻¹ • w n) := by
    by_contra! h
    exact ho ((hs (w n) (hw n)).mpr h)
  have hiMul := mul_neg_of_pos_of_neg hn hiF
  have hoMul := mul_nonneg hn.le hoF
  have hiErr := abs_le.mp (he (v n) (hv n))
  have hoErr := abs_le.mp (he (w n) (hw n))
  simp only [mul_sub] at hiErr hoErr
  have vb : |g (v n)| ≤ ‖g‖*R := by
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))
  have wb : |g (w n)| ≤ ‖g‖*R := by
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw n) (norm_nonneg _))
  exact ⟨by linarith only [hoMul,hoErr.2,(abs_le.mp wb).2],
    by linarith only [hiMul,hiErr.1,(abs_le.mp vb).1]⟩

theorem affine_uniform {D : Set V} {F : V → ℝ} {g : V →L[ℝ] ℝ}
    {x : V} (hd : HasStrictFDerivAt F g x)
    (hside : ∀ᶠ y in 𝓝 x, (y ∈ D ↔ F y < 0))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {p : ℕ → V}
    (hp : Tendsto p atTop (𝓝 x)) {c : ℝ}
    (hh : Tendsto (fun n => L n*F (p n)) atTop (𝓝 (-c)))
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : V, ‖v‖ ≤ R →
      (g v < c-ε → p n+(L n)⁻¹ • v ∈ D) ∧
      (c+ε < g v → p n+(L n)⁻¹ • v ∉ D) := by
  filter_upwards [side_uniform hL hp hside R,
    linear_uniform hd hL hp hR (show 0 < ε/2 by positivity),
    hL.eventually (eventually_gt_atTop (0:ℝ)),
    Metric.tendsto_nhds.mp hh (ε/2) (by positivity)] with n hs he hn hc
  intro v hv
  rw [Real.dist_eq,sub_neg_eq_add,abs_lt] at hc
  have err := abs_le.mp (he v hv)
  simp only [mul_sub] at err
  constructor
  · intro h
    apply (hs v hv).mpr
    by_contra! hb
    have hm := mul_nonneg hn.le hb
    linarith only [hm,err.2,hc.2,h]
  · intro h hb
    have hF := (hs v hv).mp hb
    have hm := mul_neg_of_pos_of_neg hn hF
    linarith only [hm,err.1,hc.1,h]

end Affine

variable {d : Type*} [Fintype d]

/-- Uniform subsequential affine membership for every bounded set of
shifts, away from the limiting plane itself. -/
theorem subsequential_halfspaces {D : Set (d → ℝ)}
    (hD : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (Atoms.region D))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {z : ℕ → d → ℤ}
    (i : d → ℤ) {θ φ : ℕ → d → ℝ}
    (hθ : ∀ n, θ n ∈ unitCell) (hφ : ∀ n, φ n ∈ unitCell)
    (hin : ∀ n, latticeCast (z n+i)+θ n ∈ L n • D)
    (hout : ∀ n, latticeCast (z n+i)+φ n ∉ L n • D) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ g : (d → ℝ) →L[ℝ] ℝ, g ≠ 0 ∧ ∃ c : ℝ,
      ∀ (b : d → ℤ) (R ε : ℝ), 0 ≤ R → 0 < ε →
        ∀ᶠ n in atTop, ∀ u : d → ℝ, ‖u‖ ≤ R →
          (g (latticeCast b+u) < c-ε →
            latticeCast (z (ψ n)+b)+u ∈ L (ψ n) • D) ∧
          (c+ε < g (latticeCast b+u) →
            latticeCast (z (ψ n)+b)+u ∉ L (ψ n) • D) := by
  obtain ⟨x,hx,ψ,hψ,hconv⟩ := boundary_subseq hD hL i hθ hφ hin hout
  obtain ⟨F,g,hg,hd,hside⟩ := local_form smooth hx
  let L' := L ∘ ψ
  let z' := z ∘ ψ
  let p := base L' z'
  let R' : ℝ := ‖latticeCast i‖+1
  let v := fun n => latticeCast i+θ (ψ n)
  let w := fun n => latticeCast i+φ (ψ n)
  have hL' : Tendsto L' atTop atTop := hL.comp hψ.tendsto_atTop
  have hp : Tendsto p atTop (𝓝 x) := hconv
  have hv (n : ℕ) : ‖v n‖ ≤ R' :=
    (norm_add_le _ _).trans (by unfold R'; linarith [cell_norm (hθ (ψ n))])
  have hw (n : ℕ) : ‖w n‖ ≤ R' :=
    (norm_add_le _ _).trans (by unfold R'; linarith [cell_norm (hφ (ψ n))])
  have hbIn : ∀ᶠ n in atTop, p n+(L' n)⁻¹ • v n ∈ D := by
    filter_upwards [hL'.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    change base L' z' n+(L' n)⁻¹ • (latticeCast i+θ (ψ n)) ∈ D
    rw [← scaled_shift]
    exact (mem_smul_set_iff_inv_smul_mem₀ hn.ne' _ _).mp (hin (ψ n))
  have hbOut : ∀ᶠ n in atTop, p n+(L' n)⁻¹ • w n ∉ D := by
    filter_upwards [hL'.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    change base L' z' n+(L' n)⁻¹ • (latticeCast i+φ (ψ n)) ∉ D
    rw [← scaled_shift]
    exact fun h => hout (ψ n) ((mem_smul_set_iff_inv_smul_mem₀ hn.ne' _ _).mpr h)
  have hbound := height_bound hd hside hL' hp (show 0 ≤ R' by unfold R'; positivity)
    hv hw hbIn hbOut
  let H := fun n => L' n*F (p n)
  obtain ⟨a,ha,τ,hτ,hlim⟩ := isCompact_Icc.tendsto_subseq'
    (x := H) hbound.frequently
  let χ := ψ ∘ τ
  let L'' := L ∘ χ
  let z'' := z ∘ χ
  have hχ : StrictMono χ := hψ.comp hτ
  have hL'' : Tendsto L'' atTop atTop := hL.comp hχ.tendsto_atTop
  have hbase'' : Tendsto (base L'' z'') atTop (𝓝 x) := hp.comp hτ.tendsto_atTop
  have hheight'' : Tendsto (fun n => L'' n*F (base L'' z'' n)) atTop (𝓝 (-(-a))) := by
    rw [neg_neg]
    exact hlim
  refine ⟨χ,hχ,g,hg,-a,fun b R ε hR hε => ?_⟩
  let R'' := ‖latticeCast b‖+R
  have hR'' : 0 ≤ R'' := by unfold R''; positivity
  filter_upwards [affine_uniform hd hside hL'' hbase'' hheight'' hR'' hε,
    hL''.eventually (eventually_gt_atTop (0:ℝ))] with n hn hpos
  intro u hu
  have huv : ‖latticeCast b+u‖ ≤ R'' :=
    (norm_add_le _ _).trans (by unfold R''; linarith)
  have pair := hn (latticeCast b+u) huv
  have hm : latticeCast (z (χ n)+b)+u ∈ L (χ n) • D ↔
      base L'' z'' n+(L'' n)⁻¹ • (latticeCast b+u) ∈ D := by
    rw [← scaled_shift L'' z'' n b u]
    exact mem_smul_set_iff_inv_smul_mem₀ hpos.ne' _ _
  exact ⟨fun h => hm.mpr (pair.1 h),fun h hi => pair.2 h (hm.mp hi)⟩

/-- The same subsequence decides membership along all converging
sequences of shifts with a strictly signed limiting value. -/
theorem subsequential_halfspaces_sequential {D : Set (d → ℝ)}
    (hD : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (Atoms.region D))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {z : ℕ → d → ℤ}
    (i : d → ℤ) {θ φ : ℕ → d → ℝ}
    (hθ : ∀ n, θ n ∈ unitCell) (hφ : ∀ n, φ n ∈ unitCell)
    (hin : ∀ n, latticeCast (z n+i)+θ n ∈ L n • D)
    (hout : ∀ n, latticeCast (z n+i)+φ n ∉ L n • D) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ g : (d → ℝ) →L[ℝ] ℝ, g ≠ 0 ∧ ∃ c : ℝ,
      ∀ (b : d → ℤ) (u : ℕ → d → ℝ) (v : d → ℝ),
        Tendsto u atTop (𝓝 v) →
          (g (latticeCast b+v) < c →
            ∀ᶠ n in atTop, latticeCast (z (ψ n)+b)+u n ∈ L (ψ n) • D) ∧
          (c < g (latticeCast b+v) →
            ∀ᶠ n in atTop, latticeCast (z (ψ n)+b)+u n ∉ L (ψ n) • D) := by
  obtain ⟨ψ,hψ,g,hg,c,hu⟩ := subsequential_halfspaces hD smooth hL i hθ hφ hin hout
  refine ⟨ψ,hψ,g,hg,c,fun b u v huv => ?_⟩
  let R := ‖v‖+1
  have hR : 0 ≤ R := by unfold R; positivity
  have hbound : ∀ᶠ n in atTop, ‖u n‖ ≤ R := by
    filter_upwards [Metric.tendsto_nhds.mp huv.norm 1 zero_lt_one] with n hn
    rw [Real.dist_eq,abs_lt] at hn
    unfold R
    linarith [hn.2]
  have hgconv : Tendsto (fun n => g (latticeCast b+u n)) atTop (𝓝 (g (latticeCast b+v))) :=
    g.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.add huv)
  constructor
  · intro hi
    let ε := (c-g (latticeCast b+v))/3
    have hε : 0 < ε := by unfold ε; linarith
    filter_upwards [hu b R ε hR hε,hbound,Metric.tendsto_nhds.mp hgconv ε hε] with n hn hB hc
    apply (hn (u n) hB).1
    rw [Real.dist_eq,abs_lt] at hc
    unfold ε at hc ⊢
    linarith [hc.2]
  · intro ho
    let ε := (g (latticeCast b+v)-c)/3
    have hε : 0 < ε := by unfold ε; linarith
    filter_upwards [hu b R ε hR hε,hbound,Metric.tendsto_nhds.mp hgconv ε hε] with n hn hB hc
    apply (hn (u n) hB).2
    rw [Real.dist_eq,abs_lt] at hc
    unfold ε at hc ⊢
    linarith [hc.1]

#print axioms subsequential_halfspaces
#print axioms subsequential_halfspaces_sequential

end Lattice.PlaneLimit
