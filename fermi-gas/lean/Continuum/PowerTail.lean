module

public import Continuum.SpectralCount

/-!
# Power summability without sorting the eigenvalues

Thresholds decrease geometrically. The gain from decreasing the
threshold on a finite test set is charged only to the indices above
the new threshold. The uniform bound passes to arbitrary index sets.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap Module.End Submodule
open Real Continuum.FiniteTail
namespace Continuum.PowerTail

variable {ι : Type*} {f : ι → ℝ} {C r : ℝ} {d : ℕ}

def Count (f : ι → ℝ) (C r : ℝ) (d : ℕ) :=
  ∀ n : ℕ, ∀ s : Finset ι, (∀ i ∈ s, C*r^n < f i) → s.card ≤ d^n

def cut (f : ι → ℝ) (C r : ℝ) (n : ℕ) (i : ι) := max (f i - C*r^n) 0

theorem budget {g : ι → ℝ} (h : Count f C r d) (n : ℕ) (s : Finset ι)
    {B : ℝ} (b : 0 ≤ B) (z : ∀ i, g i ≤ B) (u : ∀ i, f i ≤ C*r^n → g i ≤ 0) :
    ∑ i ∈ s, g i ≤ (d:ℝ)^n * B := by
  let a := s.filter (fun i => C*r^n < f i)
  have m := h n a (fun i w => (Finset.mem_filter.mp w).2)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => C*r^n < f i)]
  have j : ∑ i ∈ a, g i ≤ (d:ℝ)^n * B := by
    refine (Finset.sum_le_sum (fun i _ => z i)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast m) b
  exact add_le_of_le_of_nonpos j (Finset.sum_nonpos (fun i a =>
    u i (le_of_not_gt (Finset.mem_filter.mp a).2)))

theorem summable (p : 0 ≤ C) (q : 0 < r) (t : r < 1) (v : (d:ℝ)*r < 1)
    (h : Count f C r d) (k : ∀ i, f i ∈ Icc (0:ℝ) 1) : Summable f := by
  let B := fun n : ℕ => C*d*((d:ℝ)*r)^n
  have j : Summable B := (summable_geometric_of_lt_one (by positivity) v).mul_left _
  refine summable_of_sum_le (c := 1+∑' n, B n) (fun i => (k i).1) fun s => ?_
  have a (n : ℕ) : ∑ i ∈ s, cut f C r n i ≤ 1+∑ m ∈ Finset.range n, B m := by
    induction n with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,add_zero]
      have w := budget (g := cut f C r 0) h 0 s zero_le_one
        (fun i => max_le (sub_le_self _ (by positivity) |>.trans (k i).2) zero_le_one)
        (fun _ u => max_le (sub_nonpos.mpr u) le_rfl)
      simpa only [pow_zero,mul_one] using w
    | succ n ih =>
      have l : 0 ≤ C*r^(n+1) := by positivity
      have w := budget (g := fun i => cut f C r (n+1) i - cut f C r n i)
        h (n+1) s (by positivity : 0 ≤ C*r^n) (fun i => ?_) (fun i u => ?_)
      · rw [Finset.sum_sub_distrib,show (d:ℝ)^(n+1)*(C*r^n) = B n by
          unfold B; rw [mul_pow,pow_succ];ring] at w
        rw [Finset.sum_range_succ]
        linarith only [w,ih]
      · unfold cut
        rw [sub_le_iff_le_add]
        refine max_le ?_ (by positivity)
        linarith only [l,le_max_left (f i-C*r^n) (0:ℝ)]
      · exact sub_nonpos.mpr ((max_le (sub_nonpos.mpr u) le_rfl).trans (le_max_right _ _))
  have lim (i : ι) : Tendsto (fun n => cut f C r n i) atTop (𝓝 (f i)) := by
    have w := ((tendsto_const_nhds (x := f i)).sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one q.le t).const_mul C)).max (tendsto_const_nhds (x := 0))
    simpa only [cut,mul_zero,sub_zero,max_eq_left (k i).1] using w
  apply le_of_tendsto (tendsto_finsetSum s (fun i _ => lim i))
  exact Eventually.of_forall fun n => (a n).trans
    (add_le_add_right (j.sum_le_tsum _ (fun m _ => by unfold B; positivity)) _)

theorem rate (d : ℕ) {α : ℝ} (a : 0 < α) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (d:ℝ)*(x^2)^α < 1 := by
  let y := ((d:ℝ)+2)⁻¹
  have p : 0 < y := by unfold y; positivity
  have t : y < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have q := Real.rpow_lt_one p.le t (inv_pos.mpr a)
  refine ⟨Real.sqrt (y^α⁻¹),by positivity,by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity) q,?_⟩
  rw [Real.sq_sqrt (by positivity),Real.rpow_inv_rpow p.le a.ne']
  unfold y
  rw [← div_eq_mul_inv,div_lt_one (by positivity)]
  linarith

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem powers {A : H →L[ℂ] G} {b : ι → H} {e : ι → ℝ}
    (h : Rapid A d) (o : Orthonormal ℂ b) (w : ∀ i, adjoint A (A (b i)) = (e i:ℂ) • b i)
    (p : ∀ i, e i ∈ Icc (0:ℝ) 1) {α : ℝ} (a : 0 < α) :
    Summable (fun i => e i ^ α) := by
  obtain ⟨x,u,v,l⟩ := rate d a
  obtain ⟨K,k,t⟩ := h x u v
  have s : 0 < (x^2)^α := by positivity
  have z : (x^2)^α < 1 := Real.rpow_lt_one (sq_nonneg _) (pow_lt_one₀ u.le v (by norm_num)) a
  refine summable (by positivity : 0 ≤ (K^2)^α) s z l ?_
    (fun i => ⟨rpow_nonneg (p i).1 _,rpow_le_one (p i).1 (p i).2 a.le⟩)
  intro n F j
  apply SpectralCount.count o w (t n) F
  intro i hi
  rw [← rpow_lt_rpow_iff (sq_nonneg _) (p i).1 a,mul_pow,pow_right_comm x,
    mul_rpow (sq_nonneg _) (by positivity),← rpow_natCast_mul (sq_nonneg x),mul_comm (n:ℝ),
    rpow_mul_natCast (sq_nonneg x)]
  exact j i hi

end Continuum.PowerTail
