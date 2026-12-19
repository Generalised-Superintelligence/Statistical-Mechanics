module

public import Lattice.CropLimit

/-!
# Uniform localization from the crop curvature

The width difference at double resolution agrees exactly with the
estimator at twice the integer scale. Summing its curvature error along
a dyadic sequence gives an explicit geometric-series bound.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical Pointwise
open Lattice.CropBox
open Continuum.WidthOperator Continuum.WidthChange
namespace Lattice.CropLocalization

variable {d : Type*} [Fintype d]

theorem telescope {f : ℕ → ℝ} {a K η : ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hη : 0 < η) (h : ∀ r : ℕ, 1 ≤ r → |f (2*r)-f r| ≤ K/(r:ℝ)^η)
    (r : ℕ) (hr : 1 ≤ r) :
    |f r-a| ≤ (K/(1-(2:ℝ)^(-η)))/(r:ℝ)^η := by
  let z := fun n : ℕ => 2^n*r
  have hratio : (2:ℝ)^(-η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hη)
  have hpow (n : ℕ) : n ≤ (2:ℕ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hp : 1 ≤ (2:ℕ)^n := one_le_pow₀ (by norm_num)
      omega
  have hz : Tendsto z atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hm.trans ((hpow m).trans (by simpa only [z,mul_one] using Nat.mul_le_mul_left ((2:ℕ)^m) hr))
  have hw (n : ℕ) : dist (f (z n)) (f (z (n+1))) ≤
      (K/(r:ℝ)^η)*((2:ℝ)^(-η))^n := by
    have he : z (n+1)=2*z n := by unfold z; rw [pow_succ]; ring
    have hp : 1 ≤ z n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hr
    rw [dist_comm,Real.dist_eq,he]
    refine (h (z n) hp).trans_eq ?_
    rw [show (z n:ℝ) = (r:ℝ)*(2:ℝ)^n by unfold z; push_cast; ring,
      Real.mul_rpow (by positivity) (by positivity),div_mul_eq_div_mul_one_div,one_div,
      ← Real.rpow_neg (by positivity),← Real.rpow_natCast_mul (by norm_num),
      mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num)]
  have hdist := dist_le_of_le_geometric_of_tendsto₀ _ _ hratio hw (hf.comp hz)
  have hzero : z 0 = r := by simp [z]
  rw [hzero,Real.dist_eq] at hdist
  exact hdist.trans_eq (by ring)

theorem rect_double (r : ℕ) (w : d → ℝ) : rect r ((2:ℝ) • w) = rect (2*r) w := by
  unfold rect
  rw [smul_smul,Nat.cast_mul,Nat.cast_ofNat,mul_comm (r:ℝ)]

theorem value_double (q : Finset (Grid d) → ℝ) (A : Finset (Grid d)) (r : ℕ) (w : d → ℝ) :
    value q A r ((2:ℝ) • w) = (2:ℝ)^Fintype.card d * value q A (2*r) w := by
  unfold value
  rw [rect_double,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  field_simp

theorem scaled_estimate (q : Finset (Grid d) → ℝ) (A : Finset (Grid d)) (r : ℕ) (s : ℝ) :
    applyAll (fun w => s*value q A r w) = s*estimate q A r := by
  simp only [estimate,applyAll,factor]

theorem scaled_double (q : Finset (Grid d) → ℝ) (A : Finset (Grid d)) (r : ℕ) (s : ℝ) :
    applyAll (fun w => s*value q A r ((2:ℝ) • w)) / 2^Fintype.card d =
      s*estimate q A (2*r) := by
  have he : (fun w => s*value q A r ((2:ℝ) • w)) =
      (fun w => (2:ℝ)^Fintype.card d*(s*value q A (2*r) w)) := by
    funext w
    rw [value_double]
    ring
  rw [he,applyAll,factor,← applyAll,scaled_estimate,mul_div_cancel_left₀ _ (by positivity)]

theorem increment {q : Finset (Grid d) → ℝ} (A : Finset (Grid d))
    (s : ℝ) {M : ℝ} (r : ℕ) (h : Curvature (fun w => s*value q A r w) M) :
    |s*estimate q A (2*r)-s*estimate q A r| ≤ (4:ℝ)^Fintype.card d*M := by
  have h' := simultaneous h
  simpa only [scaled_double,scaled_estimate] using h'

theorem bound {q : Finset (Grid d) → ℝ} (q0 : q ∅ = 0) (inv : Invariant q)
    (sub : Subextensive q) (A : Finset (Grid d)) (s : ℝ) {η C : ℝ}
    (hη : 0 < η)
    (hC : ∀ r : ℕ, 1 ≤ r → Curvature (fun w => s*value q A r w) (C/(r:ℝ)^η))
    (r : ℕ) (hr : 1 ≤ r) :
    |s*(q A-estimate q A r)| ≤ ((4:ℝ)^Fintype.card d*C/(1-(2:ℝ)^(-η)))/(r:ℝ)^η := by
  have hf := (CropLimit.estimate_limit q0 inv sub A).const_mul s
  have hstep (n : ℕ) (hn : 1 ≤ n) :
      |s*estimate q A (2*n)-s*estimate q A n| ≤ ((4:ℝ)^Fintype.card d*C)/(n:ℝ)^η := by
    rw [mul_div_assoc]
    exact increment A s n (hC n hn)
  have h := telescope hf hη hstep r hr
  simpa only [mul_sub,abs_sub_comm] using h

#print axioms bound

end Lattice.CropLocalization
