module

public import Lattice.Relative
public import Continuum.BodyRays

/-!
# Dilating a convex cut

The first variation of the translation loss is identified directly
from the body. The finite-sample crossing bound then transfers the
limit to every choice of shifts, including shifts depending on scale.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Relative
open Continuum.Dilation Continuum.FirstVariation Continuum.BodyRays
namespace Lattice.Rescale

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
    {c : d → ℝ} {b L : ℝ}

def areaInv (d : Type*) [Fintype d] (L : ℝ) := L / L ^ Fintype.card d

theorem area_eq (d : Type*) [Fintype d] (p : 0 < L) :
    areaInv d L = L ^ (1 - (Fintype.card d:ℝ)) := by
  rw [Real.rpow_sub p,Real.rpow_one,Real.rpow_natCast,areaInv]

theorem factor (d : Type*) [Fintype d] (pb : 0 < b) (p : 0 < L) (x : ℝ) :
    areaInv d L * (2^Fintype.card d * (L*b)⁻¹ * x) =
      2^Fintype.card d / b * (x / L^Fintype.card d) := by
  unfold areaInv
  field_simp

theorem scale_ball (p : 0 < L) (ball : Metric.closedBall c b ⊆ D) :
    Metric.closedBall (L • c) (L*b) ⊆ L • D := by
  intro x hx
  rw [mem_smul_set_iff_inv_smul_mem₀ p.ne']
  apply ball
  rw [Metric.mem_closedBall,dist_eq_norm] at hx ⊢
  have e : L⁻¹ • x - c = L⁻¹ • (x - L • c) := by rw [smul_sub,inv_smul_smul₀ p.ne']
  rw [e,norm_smul_of_nonneg (by positivity : 0 ≤ L⁻¹),inv_mul_le_iff₀ p]
  exact hx

theorem normalized_loss (D : Set (d → ℝ)) (p : 0 < L) (h : d → ℤ) :
    volumeLoss (L • D) h / L ^ Fintype.card d =
      loss volume D (L⁻¹ • latticeCast h) := by
  change loss volume (L • D) (latticeCast h) / _ = _
  rw [scaling volume p,Module.finrank_pi,mul_div_cancel_left₀ _ (by positivity)]

variable {α : Type*} {l : Filter α} {R : α → ℝ}

theorem continuum (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (hc : c ∈ D) (large : Tendsto R l atTop) (h : d → ℤ) :
    Tendsto (fun n => areaInv d (R n) * volumeLoss (R n • D) h) l
      (𝓝 (variation volume D (latticeCast h))) := by
  have z : Tendsto (fun n => (R n)⁻¹) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨large.inv_tendsto_atTop,
      (large.eventually_gt_atTop 0).mono fun _ p => inv_pos.mpr p⟩
  have q := directional_limit cv op (μ := volume) bnd.measure_lt_top hc (latticeCast h)
  apply (q.comp z).congr'
  filter_upwards [large.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,← normalized_loss D hn h,areaInv,div_inv_eq_mul]
  ring

theorem per_volume (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (hc : c ∈ D) (large : Tendsto R l atTop) (h : d → ℤ) :
    Tendsto (fun n => volumeLoss (R n • D) h / R n ^ Fintype.card d) l (𝓝 0) := by
  apply ((continuum cv op bnd hc large h).div_atTop large).congr'
  filter_upwards [large.eventually_gt_atTop 0] with n hn
  unfold areaInv
  field_simp

theorem fixed_shift_limit (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (pb : 0 < b) (ball : Metric.closedBall c b ⊆ D) (large : Tendsto R l atTop)
    (A : α → Finset (d → ℤ)) {θ : α → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    (sample : ∀ n i, i ∈ A n ↔ latticeCast i + θ n ∈ R n • D) (h : d → ℤ) :
    Tendsto (fun n => areaInv d (R n) * (crossings (A n) h:ℝ)) l
      (𝓝 (variation volume D (latticeCast h))) := by
  have hc := ball (Metric.mem_closedBall_self pb.le)
  have z := (per_volume cv op bnd hc large h).const_mul (2^Fintype.card d/b)
  rw [mul_zero] at z
  have small : Tendsto (fun n => areaInv d (R n) * (crossings (A n) h:ℝ) -
      areaInv d (R n) * volumeLoss (R n • D) h) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
    filter_upwards [large.eventually_gt_atTop 0,(large.atTop_mul_const pb).eventually_gt_atTop 1]
      with n p lt
    have ball' := scale_ball p ball
    have q := count_error (cv.smul (R n)) (op.smul₀ p.ne') (bnd.smul₀ (R n))
      (u := (R n*b)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ lt)
      (c := R n • c) (by rw [inv_inv]; exact ball') (ht n) (sample n) h
    have pa : 0 < areaInv d (R n) := by unfold areaInv; positivity
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos pa,← factor d pb p]
    exact mul_le_mul_of_nonneg_left q pa.le
  simpa only [sub_add_cancel,zero_add] using small.add (continuum cv op bnd hc large h)

end Lattice.Rescale
