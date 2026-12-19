module

public import Thermal.EuclideanCuts
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Real powers of the distance resolvent

The finite sign inequalities are closed under products and limits.
This gives the exponential kernel. Gamma integration then treats every
positive real power, with an extra sign kernel present throughout.
-/

public section
open Filter Topology MeasureTheory Finset Real
namespace Thermal.Cuts
variable {ι : Type*} [Fintype ι]

lemma Admissible.power {k : ι → ι → ℝ} (hk : Admissible k) (n : ℕ) :
    Admissible (fun i j => k i j ^ n) := by
  induction n with
  | zero =>
    intro a b ha
    simpa only [pair, sign, Bool.false_eq_true, ite_false, pow_zero, one_mul] using
      ha (fun _ => false)
  | succ n ih => simpa only [pow_succ] using ih.mul hk

lemma CutCone.exponential {d : ι → ι → ℝ} (hd : CutCone d)
    (nonneg : ∀ i j, 0 ≤ d i j) {t : ℝ} (ht : 0 < t) :
    Admissible (fun i j => exp (-(d i j*t))) := by
  intro a b ha
  let f (n : ℕ) (i j : ι) := a i j * ((1 + (d i j * t) / n)^n)⁻¹
  have lim : Tendsto (fun n => ∑ i, ∑ j, f n i j) atTop
      (𝓝 (∑ i, ∑ j, a i j * exp (-(d i j*t)))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    rw [exp_neg]
    exact ((tendsto_one_add_div_pow_exp _).inv₀ (exp_pos _).ne').const_mul _
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : 0 < (n:ℝ) / t := by positivity
  have eq (i j) : ((1 + (d i j*t) / n)^n)⁻¹ =
      (((n:ℝ)/t) / ((n:ℝ)/t + d i j)) ^ n := by
    rw [← inv_pow]
    congr 1
    have a₁ := nonneg i j
    have a₂ : 0 < (n:ℝ) := by positivity
    field_simp
  simp only [f, eq]
  exact (hd.resolvent nonneg pos).power n a b ha

/-- Positive quadratic comparison with a real inverse power. -/
theorem CutCone.weighted {d k : ι → ι → ℝ} (hd : CutCone d)
    (nn : ∀ i j, 0 ≤ d i j) (hk : Admissible k) {q : ℝ} (hq : 0 < q) :
    Positive (fun i j => k i j * (1 + d i j) ^ (-q)) := by
  intro v
  let f (i j : ι) (t : ℝ) := t^(q-1)*exp (-((1+d i j)*t))
  have id (i j) : ∫ t in Set.Ioi 0, f i j t =
      (1+d i j)^(-q) * Gamma q := by
    have h := nn i j
    unfold f
    rw [integral_rpow_mul_exp_neg_mul_Ioi hq (by positivity), one_div, rpow_neg_eq_inv_rpow]
  have hi (i j) : IntegrableOn (f i j) (Set.Ioi 0) := by
    by_contra h
    have no := integral_undef h
    rw [id] at no
    have a := nn i j
    exact (mul_pos (rpow_pos_of_pos (by positivity) _) (Gamma_pos_of_pos hq)).ne' no
  let g (i j : ι) (t : ℝ) := (k i j * v i * v j) * f i j t
  have hf (i j) : IntegrableOn (g i j) (Set.Ioi 0) := (hi i j).const_mul _
  have nonneg : 0 ≤ ∫ t in Set.Ioi 0, ∑ i, ∑ j, g i j t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    have u := mul_nonneg (mul_nonneg (rpow_nonneg ht.le (q-1)) (exp_pos (-t)).le)
      ((hk.mul (hd.exponential nn ht)).positive v)
    refine u.trans_eq ?_
    simp only [mul_sum, g, f, add_mul, one_mul, neg_add, exp_add]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  apply nonneg_of_mul_nonneg_left _ (Gamma_pos_of_pos hq)
  refine nonneg.trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j), sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hf i j), sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold g
  rw [integral_const_mul, id]
  ring

end Thermal.Cuts
#print axioms Thermal.Cuts.CutCone.weighted
