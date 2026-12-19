module

public import Dipolar.GaussianMass
public import Dipolar.LayerKernel

/-!
# Bounds for the heat kernel in one angular variable
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.GaussianDual (g total)
open MeasureTheory
open Dipolar.SecondPolynomial (X)
open Dipolar.StripeContact (drop)
open Dipolar.PlaneKernel (density density_nn)
open Dipolar.TriangleSymbol (mixed)
namespace Dipolar.HeatDifference

def D (t x : ℝ) := theta (exp (-t)) 0 - theta (exp (-t)) x
def term (t x : ℝ) (k : ℤ) := g t k * (1 - cos (k*x))
def initial (t x : ℝ) (K : ℕ) := ∑ i ∈ range K, g t (↑(i+1:ℕ)) * drop (i+1) x

variable {x u t : ℝ}

theorem monotone (a : 0 < t) (e : X u ≤ X x) : D t u ≤ D t x :=
  sub_le_sub_left (MixedOrder.ordered (exp_pos _) (exp_lt_one_iff.mpr (by linarith)) e) _

theorem sign (a : 0 < t) (x : ℝ) : 0 ≤ D t x := by
  have z := monotone a (show X 0 ≤ X x by
    rw [X,cos_zero,sub_self];exact (SecondPolynomial.range x).1)
  rwa [D,sub_self] at z

theorem nn (t x : ℝ) (k : ℤ) : 0 ≤ term t x k :=
  mul_nonneg (exp_pos _).le (sub_nonneg.mpr (cos_le_one _))

theorem series (a : 0 < t) (x : ℝ) : HasSum (term t x) (D t x) := by
  have s := gaussian_sum (exp_pos (-t)) (exp_lt_one_iff.mpr (by linarith))
  have b := (cosine_sum s (fun k => k*(0:ℝ))).hasSum.sub
    (cosine_sum s (fun k => k*x)).hasSum
  convert b using 1
  funext k
  simp [term,GaussianDual.gaussian_eq,mul_sub]
  rfl

theorem ceiling (a : 0 < t) (x : ℝ) : t * √t * D t x ≤ √π/4 * x^2 := by
  have v := (series a x).mul_left (t*√t)
  apply le_of_tendsto v
  refine Eventually.of_forall fun S => ?_
  have j (k : ℤ) : term t x k ≤ (k:ℝ)^2 * g t k * (x^2/2) := by
    rw [term]
    linarith only [mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=k*x))
      (show 0 ≤ g t k from (exp_pos _).le)]
  simp only [← mul_sum]
  have d := sum_le_sum (s:=S) (fun k _ => j k)
  rw [← sum_mul] at d
  refine le_trans (mul_le_mul_of_nonneg_left d (by positivity)) ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (GaussianMass.bound a S) (by positivity : 0 ≤ x^2/2)).trans
    (by apply le_of_eq;ring)

theorem mirror (t x : ℝ) (k : ℤ) : term t x (-k) = term t x k := by
  simp [term,g,neg_mul]

theorem portion (a : 0 < t) (x : ℝ) (K : ℕ) :
    0 ≤ initial t x K ∧ 2 * initial t x K ≤ D t x := by
  have d := series a x
  have b : Summable (fun n : ℕ => term t x n) := d.summable.comp_injective (Nat.cast_injective (R:=ℤ))
  have e := (summable_nat_add_iff 1).mpr b
  have z : D t x = 2 * ∑' n : ℕ, term t x (↑(n+1:ℕ)) := by
    have h := LayerKernel.both d.summable (by simp [term])
    simp_rw [mirror] at h
    rw [d.tsum_eq,e.tsum_add e] at h
    rw [h,two_mul]
  have f : initial t x K = ∑ i ∈ range K, term t x (↑(i+1:ℕ)) := by
    simp only [initial,term,drop,EdgeSeries.cosine,Int.cast_natCast]
  rw [f,z]
  exact ⟨sum_nonneg fun i _ => nn ..,mul_le_mul_of_nonneg_left
    (e.sum_le_tsum _ (fun i _ => nn ..)) (by norm_num)⟩

end Dipolar.HeatDifference
