module

public import Lattice.SamplingPolyTube

@[expose] public section

noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical Pointwise
open Continuum.Dilation Continuum.FirstVariation
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.Sampling

namespace Lattice.SamplingPoly

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    {S : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ X] in
/-- For a linearly bounded subadditive translation loss, the short-shift
slope exists and equals the supremum over positive displacements.
This argument uses no convexity. -/
theorem derivative_of_linear (fin : μ S < ⊤) (v : X) {C : ℝ}
    (hC : 0 ≤ C) (bound : ∀ t ≥ 0, loss μ S (t • v) ≤ C*t) :
    Tendsto (fun t : ℝ => loss μ S (t • v)/t) (𝓝[>] 0)
      (𝓝 (variation μ S v)) := by
  have hs : BddAbove (slopes μ S v) := by
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (div_le_iff₀ ht).mpr (bound t ht.le)
  have hup (t : ℝ) (ht : 0 < t) :
      loss μ S (t • v)/t ≤ variation μ S v :=
    le_csSup hs ⟨t,ht,rfl⟩
  have hmul (t : ℝ) (n : ℕ) :
      loss μ S (((n : ℝ)*t) • v) ≤ n * loss μ S (t • v) := by
    induction n with
    | zero => simp [loss,leave]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_smul,add_mul,one_mul]
      exact (Continuum.ConvexSpectrum.subadditive fin _ _).trans (add_le_add ih le_rfl)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,hab⟩ := exists_lt_of_lt_csSup (available μ S v) ha
    obtain ⟨s,hspos,rfl⟩ := hb
    let ε := (loss μ S (s • v)-a*s)/(C+1)
    have pos : 0 < ε := div_pos (by
      have h := (lt_div_iff₀ hspos).mp hab
      linarith) (by linarith)
    have hbnd : C*ε < loss μ S (s • v) - a*s := by
      have eq : (C+1)*ε = loss μ S (s • v) - a*s := by
        dsimp [ε]
        field_simp
      linarith
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < ε :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds pos)
    filter_upwards [self_mem_nhdsWithin,hsmall] with t ht he
    have ht' : 0 < t := ht
    let n := ⌊s/t⌋₊
    have hn : (n : ℝ)*t ≤ s := (le_div_iff₀ ht').mp (Nat.floor_le (div_nonneg hspos.le ht'.le))
    have hn' : s < (n+1:ℝ)*t := (div_lt_iff₀ ht').mp (Nat.lt_floor_add_one _)
    have hrem : 0 ≤ s - n*t := by linarith
    have hrem' : s - n*t < t := by linarith
    have hsum := Continuum.ConvexSpectrum.subadditive fin ((n*t) • v) ((s-n*t) • v)
    rw [← add_smul,add_sub_cancel] at hsum
    have hk := hmul t n
    have he' := bound (s-n*t) hrem
    have hnon : 0 ≤ loss μ S (t • v)/t := div_nonneg measureReal_nonneg ht'.le
    have hstep : (n : ℝ)*loss μ S (t • v) ≤ s*(loss μ S (t • v)/t) := by
      calc
        _ = (n*t)*(loss μ S (t • v)/t) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hn hnon
    have herror := mul_le_mul_of_nonneg_left hrem'.le hC
    have herror' := mul_le_mul_of_nonneg_left he.le hC
    by_contra! hc
    have hcontr := mul_le_mul_of_nonneg_left hc hspos.le
    linarith
  · intro b hb
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
    exact (hup t ht).trans_lt hb

end Normed

variable {d : Type*} [Fintype d]

/-- The flat boundary cover gives global linear control of translation loss. -/
theorem flat_linear (D : Set (d → ℝ)) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : E d, loss volume (region D) v ≤ K*‖v‖ := by
  obtain ⟨R,hR⟩ := (Atoms.bounded bnd).exists_norm_le
  obtain ⟨K,thin⟩ := flat.thin R
  refine ⟨K, thin.1,?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv,loss,leave]
  have hp := norm_pos_iff.mpr hv
  apply (measureReal_mono _ (Continuum.GraphTube.finite (region D) R ‖v‖))
    |>.trans (thin.2 ‖v‖ hp)
  intro x hx
  apply Continuum.TubeVariation.crossing (y := v+x) hx.1 hx.2 (hR x hx.1)
  rw [dist_eq_norm,add_sub_cancel_right]

theorem continuum_limit (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) {α : Type*} {l : Filter α}
    {L : α → ℝ} (large : Tendsto L l atTop) (h : d → ℤ) :
    Tendsto (fun n => areaInv d (L n)*volumeLoss (L n • D) h) l
      (𝓝 (variation volume (region D) (Atoms.vec h))) := by
  obtain ⟨K,hK,H⟩ := flat_linear D bnd flat
  let v := Atoms.vec h
  have q := derivative_of_linear (S := region D) (Atoms.bounded bnd).measure_lt_top
    v (C := K*‖v‖) (by positivity) (by
      intro t ht
      exact (H (t • v)).trans_eq (by rw [norm_smul_of_nonneg ht]; ring))
  have lim : Tendsto (fun n => (L n)⁻¹) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨large.inv_tendsto_atTop,
      (large.eventually_gt_atTop 0).mono fun _ p => inv_pos.mpr p⟩
  apply (q.comp lim).congr'
  filter_upwards [large.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,div_inv_eq_mul]
  rw [Atoms.losses op.measurableSet, show ((L n)⁻¹ • v).ofLp = (L n)⁻¹ • latticeCast h by rfl,
    ← normalized_loss D hn h,areaInv]
  ring

#print axioms continuum_limit

end Lattice.SamplingPoly
