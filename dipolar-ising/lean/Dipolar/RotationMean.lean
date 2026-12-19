module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Continuous averages along an irrational rotation

Integer translates by the rotation angle change the averages by a boundary
term. Density and uniform continuity extend this to all translates, and
integration identifies the limit.
-/

@[expose] public section
noncomputable section
open Real Set Topology Filter Function MeasureTheory
open scoped Classical
namespace Dipolar.RotationMean

private def avg (g : ℝ → ℝ) (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (x + a*k)

variable {g : ℝ → ℝ} {a B : ℝ}

private lemma mean_bound {f : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (h : ∀ i, |f i| ≤ B) :
    |(n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, f k| ≤ B := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹), inv_mul_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => h i)

private lemma generator (h : ∀ x, |g x| ≤ B) (a x : ℝ) :
    Tendsto (fun n => avg g a n (x+a) - avg g a n x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_abs_tendsto_zero _ |>.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := 2*B)).div_atTop tendsto_natCast_atTop_atTop)
    (fun n => abs_nonneg _)
  intro n
  have e : avg g a n (x+a) - avg g a n x =
      (g (x + a*n) - g x) / n := by
    unfold avg
    rw [← mul_sub, ← Finset.sum_sub_distrib, div_eq_inv_mul]
    congr 1
    convert Finset.sum_range_sub (fun k : ℕ => g (x + a*k)) n using 1
    · apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring_nf
    · simp
  change |avg g a n (x+a) - avg g a n x| ≤ _
  rw [e, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (by linarith [h (x+a*n), h x])) (by positivity)

private lemma translates (h : ∀ x, |g x| ≤ B) (p : Periodic g 1) {y : ℝ}
    (hy : y ∈ AddSubgroup.closure {a, (1:ℝ)}) (x : ℝ) :
    Tendsto (fun n => avg g a n (x+y) - avg g a n x) atTop (𝓝 0) := by
  induction hy using AddSubgroup.closure_induction generalizing x with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact generator h _ _
    · obtain rfl : z = 1 := hz
      have E (n) : avg g a n (x+1) = avg g a n x := by
        simp only [avg, add_right_comm x 1, p _]
      simpa only [E, sub_self] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  | zero => simp
  | add u v _ _ ihu ihv =>
    simpa only [add_assoc, sub_add_sub_cancel, add_zero] using (ihv (x+u)).add (ihu x)
  | neg u _ ihu =>
    simpa using (ihu (x + -u)).neg

private lemma shift (ha : Irrational a) (h : ∀ x, |g x| ≤ B) (p : Periodic g 1)
    (c : UniformContinuous g) (x y : ℝ) :
    Tendsto (fun n => avg g a n (x+y) - avg g a n x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,d⟩ := Metric.uniformContinuous_iff.mp c (ε/2) (half_pos hε)
  have dense : Dense (AddSubgroup.closure {a, (1:ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa)
  obtain ⟨z,hz,hz'⟩ := dense.exists_dist_lt y hδ
  filter_upwards [Metric.tendsto_nhds.mp (translates h p hz x) (ε/2) (half_pos hε),
    eventually_gt_atTop 0] with n hn hp
  have hclose : |avg g a n (x+y) - avg g a n (x+z)| ≤ ε/2 := by
    unfold avg
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    apply mean_bound hp
    intro i
    rw [← Real.dist_eq]
    apply le_of_lt
    apply d
    rwa [dist_add_right,dist_add_left]
  rw [Real.dist_eq, sub_zero] at hn ⊢
  exact (abs_sub_le _ (avg g a n (x+z)) _).trans_lt (by linarith)

private lemma integrated (c : Continuous g) (p : Periodic g 1) {n : ℕ} (hn : 0 < n) (a : ℝ) :
    (∫ x in (0:ℝ)..1, avg g a n x) = ∫ x in (0:ℝ)..1, g x := by
  have ic (i : ℕ) : IntervalIntegrable (fun x => g (x+a*i)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have e (i : ℕ) : (∫ x in (0:ℝ)..1, g (x+a*i)) = ∫ x in (0:ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm 1]
    simpa using p.intervalIntegral_add_eq (a*i) 0
  simp only [avg, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ => ic i)]
  simp [e, nsmul_eq_mul, hn.ne']

private lemma periodic_average (ha : Irrational a) (h : ∀ x, |g x| ≤ B) (p : Periodic g 1)
    (c : UniformContinuous g) (x : ℝ) :
    Tendsto (fun n => avg g a n x) atTop (𝓝 (∫ z in (0:ℝ)..1, g z)) := by
  let D (n : ℕ) (z : ℝ) := avg g a n z - avg g a n x
  have cg := c.continuous
  have ca (n : ℕ) : Continuous (avg g a n) := by unfold avg; fun_prop
  have CD (n : ℕ) : Continuous (D n) := (ca n).sub continuous_const
  have lim (z) : Tendsto (fun n => D n z) atTop (𝓝 0) := by
    simpa [D] using shift ha h p c x (z-x)
  have bd (n : ℕ) (hn : 0 < n) (z : ℝ) : ‖D n z‖ ≤ 2 * B := by
    have b (w : ℝ) : |avg g a n w| ≤ B := mean_bound hn (fun k => h (w+a*k))
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [b z,b x])
  have H := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := 0) (b := 1) (μ := volume) (F := D) (f := fun _ => (0:ℝ)) (l := atTop)
    (fun _ => 2 * B)
    (Eventually.of_forall fun n => (CD n).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun n hn =>
      Eventually.of_forall fun z _ => bd n hn z)
    intervalIntegrable_const
    (Eventually.of_forall fun z _ => lim z)
  simp only [intervalIntegral.integral_zero] at H
  have L := H.const_sub (∫ z in (0:ℝ)..1, g z)
  rw [sub_zero] at L
  refine L.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [D]
  rw [intervalIntegral.integral_sub ((ca n).intervalIntegrable _ _) intervalIntegrable_const,
    integrated cg p hn a, intervalIntegral.integral_const]
  simp

/-- Continuous observables of an irrational circle rotation have the same
mean from every starting point. -/
theorem circle (ha : Irrational a) {G : AddCircle (1:ℝ) → ℝ} (hc : Continuous G) (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, G ↑(x + a*k)) atTop
      (𝓝 (∫ z in (0:ℝ)..1, G ↑z)) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have cm : UniformContinuous (fun z : ℝ => (z : AddCircle (1:ℝ))) :=
    uniformContinuous_of_continuousAt_zero (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ)))
      (AddCircle.continuous_mk' _).continuousAt
  apply periodic_average (g := fun z => G ↑z) (B := M) ha
  · simpa [Real.norm_eq_abs] using fun z : ℝ => hM (↑z) (mem_univ _)
  · intro z
    simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  · exact (CompactSpace.uniformContinuous_of_continuous hc).comp cm

end Dipolar.RotationMean
