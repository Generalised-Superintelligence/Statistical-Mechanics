module

public import Lattice.Atoms
public import Continuum.GraphWindow
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Compactness at an active boundary window

An active lattice window contains a site whose membership changes
under a bounded shift. After rescaling, a subsequence of its centers
converges to the boundary. The smooth defining function can be pulled
back from Euclidean coordinates to the lattice coordinate space.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical Pointwise
open Lattice.Crystal
open Continuum.GraphWindow
namespace Lattice.PlaneLimit

variable {d : Type*} [Fintype d]

def base (L : ℕ → ℝ) (z : ℕ → d → ℤ) (n : ℕ) : d → ℝ :=
  (L n)⁻¹ • latticeCast (z n)

omit [Fintype d] in
theorem scaled_shift (L : ℕ → ℝ) (z : ℕ → d → ℤ)
    (n : ℕ) (b : d → ℤ) (u : d → ℝ) :
    (L n)⁻¹ • (latticeCast (z n+b)+u) =
      base L z n+(L n)⁻¹ • (latticeCast b+u) := by
  rw [map_add, add_assoc,smul_add,base]

theorem cell_norm {u : d → ℝ} (hu : u ∈ unitCell) : ‖u‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  obtain ⟨l,r⟩ := hu i (mem_univ i)
  rw [Real.norm_eq_abs,abs_of_nonneg l]
  exact r.le

/-- Multiplying bounded shifts by an inverse diverging scale gives
a displacement tending to zero. -/
theorem inv_smul_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ℕ → ℝ} {v : ℕ → V} {R : ℝ}
    (hL : Tendsto L atTop atTop) (hv : ∀ᶠ n in atTop, ‖v n‖ ≤ R) :
    Tendsto (fun n => (L n)⁻¹ • v n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := ((_root_.tendsto_inv_atTop_zero.comp hL).norm).mul_const R
  simp only [norm_zero,zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hv] with n hn
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

/-- Find a boundary limit of active rescaled windows. -/
theorem boundary_subseq {D : Set (d → ℝ)} (hD : Bornology.IsBounded D)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {z : ℕ → d → ℤ}
    (i : d → ℤ) {θ φ : ℕ → d → ℝ}
    (hθ : ∀ n, θ n ∈ unitCell) (hφ : ∀ n, φ n ∈ unitCell)
    (hin : ∀ n, latticeCast (z n+i)+θ n ∈ L n • D)
    (hout : ∀ n, latticeCast (z n+i)+φ n ∉ L n • D) :
    ∃ x ∈ frontier D, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (base L z ∘ ψ) atTop (𝓝 x) := by
  let A := fun n => (L n)⁻¹ • (latticeCast (z n+i)+θ n)
  let B := fun n => (L n)⁻¹ • (latticeCast (z n+i)+φ n)
  have ha : ∀ᶠ n in atTop, A n ∈ D := by
    filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with n hp
    exact (mem_smul_set_iff_inv_smul_mem₀ hp.ne' _ _).mp (hin n)
  have hb : ∀ᶠ n in atTop, B n ∈ Dᶜ := by
    filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with n hp
    exact fun h => hout n ((mem_smul_set_iff_inv_smul_mem₀ hp.ne' _ _).mpr h)
  obtain ⟨x,hx,ψ,hmono,hconv⟩ := hD.isCompact_closure.tendsto_subseq'
    (x := A) (ha.mono (fun _ hn => subset_closure hn)).frequently
  have hθv : Tendsto (fun n => (L n)⁻¹ • (latticeCast i+θ n)) atTop (𝓝 0) := by
    refine inv_smul_zero (R := ‖latticeCast i‖+1) hL (Eventually.of_forall fun n => ?_)
    exact (norm_add_le _ _).trans (by linarith [cell_norm (hθ n)])
  have hφv : Tendsto (fun n => (L n)⁻¹ • (latticeCast i+φ n)) atTop (𝓝 0) := by
    refine inv_smul_zero (R := ‖latticeCast i‖+1) hL (Eventually.of_forall fun n => ?_)
    exact (norm_add_le _ _).trans (by linarith [cell_norm (hφ n)])
  have hc := hconv.sub (hθv.comp hmono.tendsto_atTop)
  have hxbase : Tendsto (base L z ∘ ψ) atTop (𝓝 x) := by
    rw [sub_zero] at hc
    refine hc.congr fun n => ?_
    simp only [Function.comp_apply,A,scaled_shift,add_sub_cancel_right]
  have hbconv : Tendsto (B ∘ ψ) atTop (𝓝 x) := by
    have j := hxbase.add (hφv.comp hmono.tendsto_atTop)
    rw [add_zero] at j
    exact j.congr fun n => (scaled_shift L z (ψ n) i (φ (ψ n))).symm
  have hxc : x ∈ closure (Dᶜ) :=
    mem_closure_of_tendsto hbconv (hmono.tendsto_atTop.eventually hb)
  refine ⟨x,?_,ψ,hmono,hxbase⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hx,hxc⟩

/-- The local defining function has a nonzero strict derivative in
the lattice coordinates. The nonzero derivative follows from the
unit vertical derivative of the smooth graph. -/
theorem local_form {D : Set (d → ℝ)} (hD : Smooth (Atoms.region D))
    {x : d → ℝ} (hx : x ∈ frontier D) :
    ∃ F : (d → ℝ) → ℝ, ∃ g : (d → ℝ) →L[ℝ] ℝ,
      g ≠ 0 ∧ HasStrictFDerivAt F g x ∧
      ∀ᶠ y in 𝓝 x, (y ∈ D ↔ F y < 0) := by
  let e : (d → ℝ) ≃L[ℝ] EuclideanSpace ℝ d :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d => ℝ)).symm
  have hfront : e x ∈ frontier (Atoms.region D) := by
    have he : e.symm.toHomeomorph ⁻¹' D = Atoms.region D := rfl
    rw [← he, ← e.symm.toHomeomorph.preimage_frontier]
    change e.symm (e x) ∈ frontier D
    simpa using hx
  obtain ⟨G,hcont,hside⟩ := hD (e x) hfront
  let g : (d → ℝ) →L[ℝ] ℝ :=
    (fderiv ℝ G.g (e x)).comp e.toContinuousLinearMap
  let F := fun y => G.g (e y)
  have hstrict := hcont.hasStrictFDerivAt_fderiv (by norm_num)
  have hd := hcont.differentiableAt (by norm_num)
  have hne : g ≠ 0 := by
    intro hh
    have htest : g (e.symm G.e) = 1 := by
      change fderiv ℝ G.g (e x) (e (e.symm G.e)) = 1
      rw [e.apply_symm_apply]
      exact Continuum.GraphWindow.vertical G hd
    rw [hh,zero_apply] at htest
    norm_num at htest
  refine ⟨F,g,hne,hstrict.comp x e.hasStrictFDerivAt,?_⟩
  exact ((e.continuousAt (x := x)).eventually hside).mono fun y hy => by
    change (e y ∈ Atoms.region D ↔ G.g (e y) < 0) at hy
    have hh : e y ∈ Atoms.region D ↔ y ∈ D := by
      change e.symm (e y) ∈ D ↔ y ∈ D
      simp
    exact hh.symm.trans hy

#print axioms boundary_subseq
#print axioms local_form

end Lattice.PlaneLimit
