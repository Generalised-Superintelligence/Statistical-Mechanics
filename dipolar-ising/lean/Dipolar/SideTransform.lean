module

public import Dipolar.SideSum

/-!
# A geometric integral for the straight sides

The triangular pair count has a clipped linear complement.
Its generating series can be integrated termwise in the
positive representation of the staggered kernel.
-/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.KernelBounds
open Dipolar.StrongPlaquette Dipolar.RectangleSplit
open Dipolar.SideSum
namespace Dipolar.SideTransform

def poly (m : ℕ) (r : ℝ) := (1 - (-r)^m)/(1+r)^2
def term (m k : ℕ) (p : Space) := amplitude true p * ratio true p ^ k * factor m k
def value (m : ℕ) (p : Space) := amplitude true p * poly m (ratio true p)

theorem series {z : ℝ} (v : ‖z‖ < 1) (m : ℕ) :
    HasSum (fun k : ℕ => (min m (k+1):ℕ) * z^k) ((1-z^m)/(1-z)^2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have b : HasSum (fun k : ℕ => (min m k:ℕ) * z^k) (z * ((1-z^m)/(1-z)^2)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one,min_zero,Nat.cast_zero,zero_mul,sub_zero]
      exact (ih.mul_left z).congr_fun fun k => by rw [pow_succ]; ring
    have e : 1-z ≠ 0 := (sub_pos.mpr ((Real.le_norm_self z).trans_lt v)).ne'
    have h : (1-z^(m+1))/(1-z)^2 = (1-z)⁻¹ + z * ((1-z^m)/(1-z)^2) := by
      rw [pow_succ]
      field_simp
      ring
    rw [h]
    apply ((hasSum_geometric_of_norm_lt_one v).add b).congr_fun
    intro k
    rw [show min (m+1) (k+1) = min m k + 1 by omega]
    push_cast
    ring

theorem sum {p : Space} (a : 0 < ratio true p) (b : ratio true p < 1) (m : ℕ) :
    HasSum (fun k => term m k p) (value m p) := by
  have r : ‖-ratio true p‖ < 1 := by rw [norm_neg,Real.norm_of_nonneg a.le]; exact b
  have v := (series r m).mul_left (amplitude true p)
  rw [sub_neg_eq_add] at v
  apply v.congr_fun
  intro k
  rw [term,factor,neg_eq_neg_one_mul (ratio true p),mul_pow]
  ring

theorem integrable (m k : ℕ) : Integrable (term m k) (law true) :=
  (PhysicalMix.term_integrable true k).mul_const _

theorem integral (m k : ℕ) : (∫ p, term m k p ∂law true) = kernel true (k+1) * factor m k := by
  rw [representation,← integral_mul_const]
  rfl

theorem absolute (m : ℕ) : Summable (fun k => ∫ p, ‖term m k p‖ ∂law true) := by
  refine ((kernel_sum true).mul_right (m:ℝ)).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
  have e : (∫ p, ‖term m k p‖ ∂law true) = kernel true (k+1) * ‖factor m k‖ := by
    rw [representation,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [valid true] with p v
    rw [term,norm_mul,Real.norm_of_nonneg (mul_pos v.1 (pow_pos v.2.1 k)).le]
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (kernel_pos true k).le
  rw [factor,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_natCast]
  exact_mod_cast min_le_left m (k+1)

theorem ae (m : ℕ) : (fun p => ∑' k, term m k p) =ᵐ[law true] value m := by
  filter_upwards [valid true] with p v
  exact (sum v.2.1 v.2.2 m).tsum_eq

theorem finite (m : ℕ) : Integrable (value m) (law true) :=
  (PlaneKernel.sum_integrable (integrable m) (absolute m)).congr (ae m)

theorem representation (m : ℕ) : total m = ∫ p, value m p ∂law true := by
  unfold total
  simp_rw [← integral]
  rw [integral_tsum_of_summable_integral_norm (integrable m) (absolute m)]
  exact integral_congr_ae (ae m)

end Dipolar.SideTransform
