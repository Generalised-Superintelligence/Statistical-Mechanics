module

public import Continuum.PowerCaps

/-!
# A comparison principle for fractional moments from all capped traces
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.PowerCaps
namespace Continuum.PowerComparison

variable {ι κ : Type*} {e : ι → ℝ} {w : κ → ℝ} {q : ℝ}

def test (e : ι → ℝ) (q r : ℝ) := r^(q-2) * (∑' i, min r (e i))

theorem formula (s : Summable e) (p : ∀ i, 0 ≤ e i)
    (a : 0 < q) (b : q < 1) (f : Summable fun i => e i^q) :
    (∫ r in Ioi 0, test e q r) = scale q * (∑' i, e i^q) := by
  let J := Function.support e
  let _ : Countable J := s.countable_support.to_subtype
  have d : EqOn (test e q) (fun r => ∑' i : J, mix q (e i) r) (Ioi 0) := by
    intro r u
    have t : 0 < r := u
    have z : (∑' i : J, min r (e i)) = ∑' i, min r (e i) := by
      apply tsum_subtype_eq_of_support_subset (f := fun i => min r (e i))
      intro i v h
      exact v (by simp only [h,min_eq_right t.le])
    simp only [test,mix,tsum_mul_left,z]
  have j (i : J) : (∫ r in Ioi 0, ‖mix q (e i) r‖) = scale q * e i^q := by
    rw [← integral a b (p i)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r t => Real.norm_of_nonneg ?_
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt t) _) (le_min (le_of_lt t) (p i))
  have g : Summable fun i : J => ∫ r in Ioi 0, ‖mix q (e i) r‖ := by
    simp_rw [j]
    exact (f.subtype _).mul_left _
  rw [setIntegral_congr_fun measurableSet_Ioi d,
    ← integral_tsum_of_summable_integral_norm (fun i : J => finite a b (p i)) g]
  simp_rw [integral a b (p _),tsum_mul_left]
  congr 1
  apply tsum_subtype_eq_of_support_subset (f := fun i => e i ^ q)
  intro i v h
  exact v (by simp only [h,Real.zero_rpow a.ne'])

theorem finite_test (s : Summable e) (p : ∀ i, 0 ≤ e i)
    (a : 0 < q) (b : q < 1) (f : Summable fun i => e i^q) :
    IntegrableOn (test e q) (Ioi 0) := by
  by_cases h : ∀ i, e i = 0
  · apply integrableOn_zero.congr_fun _ measurableSet_Ioi
    intro r t
    simp [test,h,min_eq_right (le_of_lt t)]
  push Not at h
  obtain ⟨i,h⟩ := h
  have z : 0 < ∑' i, e i^q :=
    (Real.rpow_pos_of_pos (lt_of_le_of_ne (p i) (Ne.symm h)) q).trans_le
      (f.le_tsum i (fun k _ => Real.rpow_nonneg (p k) _))
  by_contra k
  have t := formula s p a b f
  rw [integral_undef k] at t
  exact (mul_pos (positive a b) z).ne t

theorem moments (s : Summable e) (p : ∀ i, 0 ≤ e i)
    (t : Summable w) (k : ∀ i, 0 ≤ w i)
    (h : ∀ r : ℝ, 0 < r → (∑' i, min r (e i)) ≤ ∑' j, min r (w j))
    (a : 0 < q) (b : q < 1) (f : Summable fun i => w i^q) :
    Summable (fun i => e i^q) ∧ (∑' i, e i^q) ≤ ∑' i, w i^q := by
  have u (S : Finset ι) : (∑ i ∈ S, e i ^ q) ≤ (∑' i, w i^q) := by
    let g (i : S) := e i
    have v : Summable g := (hasSum_fintype _).summable
    have z : Summable (fun i => g i ^ q) := (hasSum_fintype _).summable
    have l : ∀ i, 0 ≤ g i := fun i => p _
    have y : (∫ r in Ioi 0, test g q r) ≤ ∫ r in Ioi 0, test w q r := by
      apply setIntegral_mono_on (finite_test v l a b z) (finite_test t k a b f) measurableSet_Ioi
      intro r r₀
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt r₀) _)
      have m (i : ι) : 0 ≤ min r (e i) := le_min (le_of_lt r₀) (p i)
      have j := s.of_nonneg_of_le m (fun i => min_le_right r (e i))
      rw [tsum_fintype]
      unfold g
      rw [Finset.sum_coe_sort S (fun i => min r (e i))]
      exact (j.sum_le_tsum _ (fun i _ => m i)).trans (h r r₀)
    rw [formula v l a b z,formula t k a b f,mul_le_mul_iff_right₀ (positive a b),tsum_fintype] at y
    simpa only [g,Finset.sum_coe_sort S (fun i => e i ^ q)] using y
  have v := summable_of_sum_le (fun i => Real.rpow_nonneg (p i) q) u
  exact ⟨v,le_of_tendsto v.hasSum (Eventually.of_forall u)⟩

end Continuum.PowerComparison
