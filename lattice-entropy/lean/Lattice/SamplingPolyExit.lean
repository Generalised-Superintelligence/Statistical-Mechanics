module

public import Lattice.SamplingPolyCount

@[expose] public section

noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample Lattice.Sampling
open Continuum.Dilation Continuum.FirstVariation

namespace Lattice.SamplingPoly

variable {d : Type*} [Fintype d]

theorem variation_scale (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (v : E d) {a : ℝ} (ha : 0 < a) :
    variation volume (region D) (a • v) = a*variation volume (region D) v := by
  obtain ⟨K,hK,H⟩ := flat_linear D bnd flat
  have hbd : BddAbove (slopes volume (region D) v) := by
    refine ⟨K*‖v‖,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    apply (div_le_iff₀ hs).mpr
    exact (H (s • v)).trans_eq (by rw [norm_smul_of_nonneg hs.le]; ring)
  have heq : slopes volume (region D) (a • v) =
      (fun b : ℝ => a*b) '' slopes volume (region D) v := by
    ext b
    constructor
    · rintro ⟨s,hs,rfl⟩
      refine ⟨loss volume (region D) ((s*a) • v)/(s*a), ⟨s*a,mul_pos hs ha,rfl⟩,?_⟩
      dsimp
      rw [smul_smul]
      field_simp [ha.ne',hs.ne']
    · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
      refine ⟨s/a,div_pos hs ha,?_⟩
      dsimp
      rw [smul_smul,div_mul_cancel₀ _ ha.ne']
      field_simp [ha.ne',hs.ne']
  change sSup (slopes volume (region D) (a • v)) =
    a*sSup (slopes volume (region D) v)
  rw [heq]
  exact (IsLUB.mul_left ha.le (isLUB_csSup (available _ _ _) hbd)).csSup_eq
    ((available volume (region D) v).image (fun b : ℝ => a*b))

/-- The defect in multiplying a fixed displacement by an integer has
size O(1/L) after area normalization, uniformly in the shift. -/
theorem long_defect (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D)
    (h : d → ℤ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℝ), 1 ≤ L → ∀ θ ∈ unitCell,
      0 ≤ (m:ℝ) * (areaInv d L * crossings (sites bnd L θ) h) -
        areaInv d L * crossings (sites bnd L θ) (m • h) ∧
      (m:ℝ) * (areaInv d L * crossings (sites bnd L θ) h) -
        areaInv d L * crossings (sites bnd L θ) (m • h) ≤ K/L := by
  choose K hK H using fun k : ℕ => turns_bound D op bnd flat regular h k
  refine ⟨∑ k ∈ Finset.range m, K k,Finset.sum_nonneg (fun k _ => hK k),?_⟩
  intro L hp θ hθ
  let A := sites bnd L θ
  have eqNat := long_crossings A h m
  have eq : (m:ℝ)*crossings A h = crossings A (m • h) +
      ∑ k ∈ Finset.range m, ((turns A (k • h) h).card : ℝ) := by exact_mod_cast eqNat
  have pos : 0 ≤ areaInv d L := by unfold areaInv; positivity [zero_lt_one.trans_le hp]
  have id : (m:ℝ) * (areaInv d L * crossings A h) -
      areaInv d L * crossings A (m • h) =
      ∑ k ∈ Finset.range m, areaInv d L * ((turns A (k • h) h).card : ℝ) := by
    rw [← Finset.mul_sum]
    linear_combination (areaInv d L) * eq
  rw [id]
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg pos (Nat.cast_nonneg _)),?_⟩
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun k _ => H k L hp θ hθ

set_option maxHeartbeats 2000000 in
/-- The fixed-displacement exit count of a bounded regular-open
polyhedral region converges uniformly over the lattice shift. The
limit is its directional first variation of translation loss. -/
theorem uniform_exit (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D)
    (h : d → ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ θ ∈ unitCell,
      |areaInv d L * (crossings (sites bnd L θ) h : ℝ) -
        variation volume (region D) (vec h)| < ε := by
  obtain ⟨C,hC,cap⟩ := flat_bound D op bnd flat
  obtain ⟨k,hk⟩ := exists_nat_gt (3*C/ε+1)
  let m := k+1
  have hm : 0 < (m:ℝ) := by dsimp [m]; positivity
  have hlarge : C < (m:ℝ)*ε/3 := by
    have h : 3*C/ε < (m:ℝ) := by dsimp [m]; push_cast; linarith
    have hh := (div_lt_iff₀ hε).mp h
    linarith
  obtain ⟨K,hK,defect⟩ := long_defect D op bnd flat regular h m
  let v := variation volume (region D) (vec h)
  have cont : Tendsto (fun L : ℝ => areaInv d L * volumeLoss (L • D) (m • h))
      atTop (𝓝 ((m:ℝ)*v)) := by
    rw [← variation_scale D bnd flat (vec h) hm,← TubeCounting.direction_scale]
    exact continuum_limit D op bnd flat tendsto_id (m • h)
  have small : Tendsto (fun L : ℝ => K/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hpos : 0 < (m:ℝ)*ε/3 := by positivity
  have left : ∀ᶠ L : ℝ in atTop,
      (m:ℝ)*v-(m:ℝ)*ε/3 < areaInv d L * volumeLoss (L • D) (m • h) :=
    cont.eventually (Ioi_mem_nhds (by linarith))
  have right : ∀ᶠ L : ℝ in atTop,
      areaInv d L * volumeLoss (L • D) (m • h) < (m:ℝ)*v+(m:ℝ)*ε/3 :=
    cont.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (1:ℝ),left,right,small.eventually (Iio_mem_nhds hpos)]
    with L p hlo hhi hsmall θ hθ
  have hbound := abs_le.mp (cap L p θ hθ (m • h))
  have hdef := defect L p θ hθ
  unfold crossingDefect at hbound
  rw [mul_sub] at hbound
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hm.le
    change (m:ℝ)*(-ε) < (m:ℝ)*(areaInv d L*crossings (sites bnd L θ) h - v)
    linarith
  · apply lt_of_mul_lt_mul_left _ hm.le
    change (m:ℝ)*(areaInv d L*crossings (sites bnd L θ) h - v) < (m:ℝ)*ε
    linarith

/-- The corresponding exit-count limit for any sequence of choices of shifts. -/
theorem exit_limit (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) {θ : ℕ → d → ℝ}
    (ht : ∀ n, θ n ∈ unitCell) (h : d → ℤ) :
    Tendsto (fun n => areaInv d (L n)*(crossings (sites bnd (L n) (θ n)) h:ℝ))
      atTop (𝓝 (variation volume (region D) (vec h))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun _ => ha.trans_le (norm_nonneg _))
  · intro ε hε
    filter_upwards [large.eventually (uniform_exit D op bnd flat regular h hε)] with n hn
    simpa only [Real.norm_eq_abs] using hn (θ n) (ht n)

#print axioms uniform_exit
#print axioms exit_limit

end Lattice.SamplingPoly
