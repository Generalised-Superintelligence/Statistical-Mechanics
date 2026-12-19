module

public import Thermal.SourceTilt
public import Mathlib.Analysis.Real.Sqrt

/-!
# Finite source comparison with a covariance row bound

The linear term uses only the unperturbed means. The quadratic term
uses the absolute row sums for the interpolating measures. Symmetry of
covariance gives the same bound for columns.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.SourceTilt
namespace Thermal.SourceCost

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
variable (H : Ω → ℝ) (a : ι → ℝ) (X : ι → Ω → ℝ)

def pairing (x : Ω) := ∑ i, a i * X i x

def rows (R : ℝ) := ∀ i, ∑ j, |cov H (X i) (X j)| ≤ R

theorem symmetric (f g : Ω → ℝ) : cov H f g = cov H g f := by
  simp only [cov,mul_comm]

theorem linear : mean H (pairing a X) = ∑ i, a i * mean H (X i) := by
  have r := Gibbs.total 1 H (fun i x => a i * X i x)
  simpa only [pairing,mean,Gibbs.scale] using! r

theorem combine (f : Ω → ℝ) :
    cov H (pairing a X) f = ∑ i, a i * cov H (X i) f := by
  have r : (fun x => pairing a X x * f x) =
      pairing a (fun i x => X i x * f x) := by
    ext x
    simp only [pairing,sum_mul,mul_assoc]
  rw [cov,r,linear,linear,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [cov]; ring

theorem quadratic :
    cov H (pairing a X) (pairing a X) = ∑ i, ∑ j, a i*a j*cov H (X i) (X j) := by
  rw [combine]
  apply sum_congr rfl
  intro i _
  rw [symmetric H (X i),combine,mul_sum]
  exact sum_congr rfl fun j _ => by rw [symmetric H (X j),mul_assoc]

theorem entry (x y k : ℝ) : x*y*k ≤ (x^2*|k| + y^2*|k|)/2 := by
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg (sq_nonneg (x-y)) h]
  · rw [abs_of_nonpos h]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x+y)) h]

theorem bound {R : ℝ} (h : rows H X R) :
    cov H (pairing a X) (pairing a X) ≤ R * ∑ i, (a i)^2 := by
  let k := fun i j => |cov H (X i) (X j)|
  have e : ∑ i, ∑ j, (a j)^2*k i j = ∑ i, ∑ j, (a i)^2*k i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [k,symmetric H (X j) (X i)]
  have z : ∑ i, ∑ j, (a i)^2*k i j ≤ R * ∑ i, (a i)^2 := by
    rw [mul_comm R,sum_mul]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  rw [quadratic]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    entry (a i) (a j) (cov H (X i) (X j))) ?_
  simp only [← sum_div,sum_add_distrib]
  unfold k at e z
  linarith

variable [Nonempty Ω]

theorem change {R : ℝ}
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, rows (tilt H (pairing a X) t) X R) :
    |logSum (tilt H (pairing a X) 1) - logSum H| ≤
      √(∑ i, (a i)^2) * √(∑ i, (mean H (X i))^2) + R * (∑ i, (a i)^2) / 2 := by
  have s : 0 ≤ R * (∑ i, (a i)^2) := by
    rcases isEmpty_or_nonempty ι with g|g
    · simp
    · obtain ⟨i⟩ := g
      have z := (sum_nonneg fun j _ => abs_nonneg _).trans (h (1/2) (by constructor <;> norm_num) i)
      exact mul_nonneg z (sum_nonneg fun _ _ => sq_nonneg _)
  have e := upper H (pairing a X) (R * ∑ i, (a i)^2) fun t ht => bound _ _ _ (h t ht)
  have l := lower H (pairing a X)
  rw [linear] at e l
  apply abs_le.mpr
  constructor
  · have neg := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => -a i) (fun i => mean H (X i))
    simp only [neg_mul,sum_neg_distrib,neg_sq] at neg
    linarith only [neg,l,s]
  · exact e.trans (add_le_add (Real.sum_mul_le_sqrt_mul_sqrt univ a _) le_rfl)

end Thermal.SourceCost
