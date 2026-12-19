module

public import Lattice.LayerSlopeSector
public import Mathlib.Topology.Instances.Matrix

/-!
# Passing the Pick property through finite compression limits

The dimension may vary along the approximating family. The compressed
dimension is fixed. The uniform sector bound preserves nonsingularity
at the limit, which makes the inverse and the trace continuous.
-/

@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder Topology
open Filter
namespace Lattice.LayerSlope

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem unit_det_of_sector (M : Matrix κ κ ℂ) (z : ℂ) (hz : |z.im| < Real.pi)
    (hM : ∀ x : κ → ℂ, sectorMargin z * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ)‖ ^ 2 ≤
      (rotation z * (star x ⬝ᵥ (M *ᵥ x))).re) : IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hzero : M *ᵥ (x-y) = 0 := by simp [Matrix.mulVec_sub, hxy]
  have hb := hM (x-y)
  rw [hzero, dotProduct_zero, mul_zero, Complex.zero_re] at hb
  have hm := sectorMargin_positive z hz
  have hn : ‖(WithLp.toLp 2 (x-y) : EuclideanSpace ℂ κ)‖ = 0 := by
    by_contra h
    exact (not_lt_of_ge hb) (mul_pos hm (sq_pos_of_ne_zero h))
  have hv : (WithLp.toLp 2 (x-y) : EuclideanSpace ℂ κ) = 0 := norm_eq_zero.mp hn
  have hv' := congrArg WithLp.ofLp hv
  exact sub_eq_zero.mp hv'

theorem continuousAt_inverse (M : Matrix κ κ ℂ) (hM : IsUnit M.det) :
    ContinuousAt (fun A : Matrix κ κ ℂ => A⁻¹) M := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (IsUnit.ne_zero hM)

omit [DecidableEq κ] in
theorem quadratic_limit {α : Type*} {l : Filter α} {M : α → Matrix κ κ ℂ} {B : Matrix κ κ ℂ}
    (hM : Tendsto M l (𝓝 B)) (z : ℂ) (x : κ → ℂ) :
    Tendsto (fun n => (rotation z * (star x ⬝ᵥ (M n *ᵥ x))).re) l
      (𝓝 ((rotation z * (star x ⬝ᵥ (B *ᵥ x))).re)) := by
  have h : Continuous (fun A : Matrix κ κ ℂ => (rotation z * (star x ⬝ᵥ (A *ᵥ x))).re) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  exact h.continuousAt.tendsto.comp hM

theorem trace_limit {α : Type*} {l : Filter α} {M D : α → Matrix κ κ ℂ} {B C : Matrix κ κ ℂ}
    (hM : Tendsto M l (𝓝 B)) (hD : Tendsto D l (𝓝 C)) (hB : IsUnit B.det) :
    Tendsto (fun n => (Matrix.trace ((M n)⁻¹ * D n)).im) l (𝓝 (Matrix.trace (B⁻¹ * C)).im) := by
  have h := ((continuousAt_inverse B hB).tendsto.comp hM).mul hD
  exact Complex.continuous_im.continuousAt.tendsto.comp
    (continuous_id.matrix_trace.continuousAt.tendsto.comp h)

theorem pick_limit {α : Type*} {l : Filter α} [l.NeBot]
    {M D : α → Matrix κ κ ℂ} {B C : Matrix κ κ ℂ}
    (hM : Tendsto M l (𝓝 B)) (hD : Tendsto D l (𝓝 C)) (z : ℂ) (hz : |z.im| < Real.pi)
    (hSector : ∀ x : κ → ℂ, ∀ᶠ n in l,
      sectorMargin z * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ κ)‖ ^ 2 ≤
        (rotation z * (star x ⬝ᵥ (M n *ᵥ x))).re)
    (hPick : ∀ᶠ n in l, 0 ≤ (Matrix.trace ((M n)⁻¹ * D n)).im) :
    IsUnit B.det ∧ 0 ≤ (Matrix.trace (B⁻¹ * C)).im := by
  have hb := unit_det_of_sector B z hz fun x =>
    le_of_tendsto_of_tendsto tendsto_const_nhds (quadratic_limit hM z x) (hSector x)
  exact ⟨hb, le_of_tendsto_of_tendsto tendsto_const_nhds (trace_limit hM hD hb) hPick⟩

theorem finite_compression_limit {α : Type*} {l : Filter α} [l.NeBot] {ι : α → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (G : ∀ n, Matrix (ι n) (ι n) ℂ) (V : ∀ n, Matrix (ι n) κ ℂ)
    (hG : ∀ n, (G n).PosSemidef) (hC : ∀ n, (1-G n).PosSemidef)
    (hV : ∀ n, (V n)ᴴ * V n = 1) (z : ℂ) (hz : |z.im| < Real.pi) (ht : 0 ≤ z.im)
    {B C : Matrix κ κ ℂ}
    (hM : Tendsto (fun n => exponentialCompression (G n) (V n) z) l (𝓝 B))
    (hD : Tendsto (fun n => derivativeCompression (G n) (V n) z) l (𝓝 C)) :
    IsUnit B.det ∧ 0 ≤ (Matrix.trace (B⁻¹ * C)).im := by
  apply pick_limit hM hD z hz
  · intro x
    exact Eventually.of_forall fun n => sector_bound _ (hG n) (hC n) _ (hV n) z hz x
  · exact Eventually.of_forall fun n => trace_pick _ (hG n) (hC n) _ (hV n) z ht (abs_lt.mp hz).2

end Lattice.LayerSlope
