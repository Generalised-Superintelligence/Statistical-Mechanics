module

public import Lattice.Rescale

/-!
# Sampling error on the area scale

The occupied sites are constructed from the region itself. After
subtracting the bulk term, the variance and its shift average differ
by o(L^(d−1)) for arbitrary shifts and almost everywhere convergent
occupations. Neither curvature nor a fixed temperature scale is used.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface Lattice.Relative
open Lattice.WeightLimit Lattice.Rescale Continuum.Dilation Continuum.FirstVariation
namespace Lattice.ConvexSample

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {c : d → ℝ}

def sites (bnd : Bornology.IsBounded D) (L : ℝ) : (d → ℝ) → Finset (d → ℤ) :=
  (finiteSamples_of_bounded (L • D) (bnd.smul₀ L)).choose

theorem sampled (bnd : Bornology.IsBounded D) (L : ℝ) :
    ∀ θ ∈ unitCell, ∀ i, i ∈ sites bnd L θ ↔ latticeCast i + θ ∈ L • D :=
  (finiteSamples_of_bounded (L • D) (bnd.smul₀ L)).choose_spec

variable {L : ℕ → ℝ} {a : ℕ → UnitAddTorus d → ℝ} {a₀ : UnitAddTorus d → ℝ}

theorem projection_limit (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (large : Tendsto L atTop atTop)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell) (h : d → ℤ) :
    Tendsto (fun n => areaInv d (L n) * (crossings (sites bnd (L n) (θ n)) h:ℝ)) atTop
      (𝓝 (variation volume D (latticeCast h))) := by
  obtain ⟨c,hc⟩ := ne
  obtain ⟨b,p,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hc)
  exact fixed_shift_limit cv op bnd p ball large _ ht (fun n => sampled bnd _ _ (ht n)) h

theorem mean_limit (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (hc : c ∈ D) (large : Tendsto L atTop atTop)
    (ha : ∀ n, Occupation (a n)) (h₀ : Occupation a₀)
    (lim : ∀ᵐ t, Tendsto (fun n => a n t) atTop (𝓝 (a₀ t))) :
    Tendsto (fun n => Surface.average (a n) (sites bnd (L n)) / L n ^ Fintype.card d)
      atTop (𝓝 0) := by
  let V := fun n (h : d → ℤ) => loss volume D ((L n)⁻¹ • latticeCast h)
  have cap (n : ℕ) (h : d → ℤ) : |V n h| ≤ volume.real D := by
    rw [abs_of_nonneg (show 0 ≤ V n h from measureReal_nonneg)]
    exact measureReal_mono sdiff_subset bnd.measure_lt_top.ne
  have q := against_bounded (fun n => (parseval (ha n)).summable) (parseval h₀).summable
    (weights ha h₀ lim) cap
  have base : Tendsto (fun n => ∑' h, weight (coeff a₀) h * V n h) atTop (𝓝 0) := by
    rw [← tsum_zero (β := (d → ℤ)) (α := ℝ)]
    apply tendsto_tsum_of_dominated_convergence ((parseval h₀).summable.mul_right (volume.real D))
    · intro h
      have vl : Tendsto (fun n => V n h) atTop (𝓝 0) := by
        refine (per_volume cv op bnd hc large h).congr' ?_
        filter_upwards [large.eventually_gt_atTop 0] with n p
        exact normalized_loss D p h
      simpa only [mul_zero] using vl.const_mul (weight (coeff a₀) h)
    · refine Eventually.of_forall fun n h => ?_
      have p : 0 ≤ weight (coeff a₀) h := Complex.normSq_nonneg _
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg p]
      exact mul_le_mul_of_nonneg_left (cap n h) p
  have both := q.add base
  simp only [sub_add_cancel,add_zero] at both
  refine both.congr' ?_
  filter_upwards [large.eventually_gt_atTop 0] with n p
  rw [shift_sum _ (op.smul₀ p.ne').measurableSet (bnd.smul₀ (L n)).measure_lt_top _
    (sampled bnd (L n)) (ha n),← tsum_div_const]
  refine tsum_congr fun h => ?_
  rw [mul_div_assoc,normalized_loss D p h]

theorem variance_limit (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (large : Tendsto L atTop atTop)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    (ha : ∀ n, Occupation (a n)) (h₀ : Occupation a₀)
    (lim : ∀ᵐ t, Tendsto (fun n => a n t) atTop (𝓝 (a₀ t))) :
    Tendsto (fun n => areaInv d (L n) * (excess (a n) (sites bnd (L n) (θ n)) -
      Surface.average (a n) (sites bnd (L n)))) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := ne
  obtain ⟨b,p,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hc)
  have z := (mean_limit cv op bnd hc large ha h₀ lim).const_mul (2^Fintype.card d/b)
  rw [mul_zero] at z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [large.eventually_gt_atTop 0,(large.atTop_mul_const p).eventually_gt_atTop 1]
    with n pos gt
  have q := variance_error (cv.smul (L n)) (op.smul₀ pos.ne') (bnd.smul₀ (L n))
    (u := (L n*b)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ gt)
    (c := L n • c) (by rw [inv_inv]; exact scale_ball pos ball)
    (ht n) (sampled bnd (L n)) (ha n)
  have pa : 0 < areaInv d (L n) := by unfold areaInv; positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos pa,← factor d p pos]
  exact mul_le_mul_of_nonneg_left q pa.le

theorem cooling (cv : Convex ℝ D) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ne : D.Nonempty) (large : Tendsto L atTop atTop)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e) (null : volume {t | e t = μ} = 0)
    {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun n => areaInv d (L n) * (excess (Cooling.occupation e μ (T n))
      (sites bnd (L n) (θ n)) -
      Surface.average (Cooling.occupation e μ (T n)) (sites bnd (L n)))) atTop (𝓝 0) :=
  variance_limit cv op bnd ne large ht (fun _ => Cooling.valid me μ _)
    (sea (Cooling.sea_meas me μ)) (Cooling.limit null nonneg cool)

end Lattice.ConvexSample
