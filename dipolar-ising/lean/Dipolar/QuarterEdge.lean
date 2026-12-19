module

public import Dipolar.FourierSquare

/-!
# A stronger angular estimate for nonnegative cosine coordinates

Every remaining Jacobi factor is at least its value at a quarter
turn. At this angle the odd modes vanish. The first two terms of
the alternating series suffice after taking a tangent to the square.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.GaussianProduct Dipolar.GaussianTheta Dipolar.PlaneKernel
open Dipolar.AngularProduct Dipolar.ExactPowers
open Dipolar.QuarterIntegral (series integrate)
open Dipolar.FourierSquare (dipole)

namespace Dipolar.QuarterEdge

def test (q : ℝ) := (1-q^2)^2
def poly (q : ℝ) := 8*q^2*test q*(2*(1-2*q^4)-test q*(1+q^2)^2)
def terms : List Term := [(2,8),(4,-16),(6,-8),(8,32),(10,-24),(12,16),(14,-8)]

variable {q x y u v : ℝ}

theorem pair (a : 0 ≤ cos x) (b : 0 ≤ cos y) (r : ℝ) (p : 0 < r) :
    multiplier r (π/2) ^ 2 ≤ multiplier r x * multiplier r y := by
  simp only [multiplier,cos_pi_div_two,mul_zero,add_zero,sq (1+r^2)]
  exact mul_le_mul (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)

theorem quarter (p : 0 < q) (lt : q < 1) : theta q (π/2) = theta (q^4) π := by
  let f := fun j : ℤ => gaussian q j * cos (j*(π/2))
  have e (n : ℕ) : f (-(n:ℤ)) = f n := by simp [f,gaussian,neg_mul]
  have h : Summable f := cosine_sum (gaussian_sum p lt) _
  have a : Summable (fun n : ℕ => f n) := h.comp_injective Nat.cast_injective
  have b : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    h.comp_injective (neg_injective.comp Nat.cast_injective)
  have t := Summable.tsum_of_nat_of_neg (f := f) a b
  simp_rw [e,(QuarterTurn.group a).2] at t
  have r (j : ℕ) : QuarterTurn.block (fun n : ℕ => f n) j = EdgeMinorant.term (q^4) j := by
    simp only [QuarterTurn.block,f,gaussian,EdgeMinorant.term,Int.natAbs_natCast,Int.cast_natCast]
    push_cast
    rw [show (2*(j:ℝ)+1)*(π/2) = j*π + π/2 by ring,
      show 2*(j:ℝ)*(π/2) = j*π by ring,cos_add,cos_nat_mul_pi,sin_nat_mul_pi,
      cos_pi_div_two,mul_zero,zero_mul,sub_zero,mul_zero,add_zero,mul_pow,← pow_mul]
    norm_num
  simp_rw [r] at t
  rw [(EdgeMinorant.symmetry (by positivity : 0 < q^4) (pow_lt_one₀ p.le lt (by norm_num))).2]
  change ∑' i, f i = _
  rw [t,two_mul,show f 0 = 1 by simp [f,gaussian]]

theorem estimate (p : 0 < q) (lt : q < 1) :
    1-2*q^4 ≤ theta q (π/2) := by
  rw [quarter p lt]
  have a : q^4 < 1 := pow_lt_one₀ p.le lt (by decide)
  have k : (0:ℝ) < q^4 := by positivity
  apply le_trans _ (EdgeMinorant.alternating k a)
  unfold EdgeMinorant.approx
  linarith only [pow_le_pow_of_le_one k.le a.le (by decide : 4 ≤ 9),
    pow_le_pow_of_le_one k.le a.le (by decide : 16 ≤ 25)]

theorem compare (p : 0 < q) (lt : q < 1) (a : 0 ≤ cos x) (b : 0 ≤ cos y)
    (eq : coord x + coord y = coord u + coord v) (h : 0 ≤ gap x y u v) :
    poly q * (2 * gap x y u v) ≤ theta q x * theta q y - theta q u * theta q v := by
  have t := product_comparison (pair a b) (by rw [multiplier,cos_pi_div_two];positivity)
    p lt eq h
  simp only [multiplier,cos_pi_div_two,mul_zero,add_zero] at t
  have d : poly q * (1+q^2)^2 ≤ 8*q^2 * theta q (π/2)^2 := by
    rw [poly,mul_assoc (8*q^2),mul_assoc (8*q^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (estimate p lt)
      (show 0 ≤ test q*(1+q^2)^2 by unfold test;positivity),
      sq_nonneg (theta q (π/2) - test q*(1+q^2)^2)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+q^2)^2)
  linarith only [t,mul_le_mul_of_nonneg_right d h]

theorem expansion (q : ℝ) : series terms q = poly q := by
  norm_num [series,terms,poly,test]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem constant : 116/100 < value terms := by
  have e : 1160000000 < certificate terms := by decide +kernel
  have t := ExactPowers.bound terms
  have c : (1160000000:ℝ) < certificate terms := by exact_mod_cast e
  norm_num [ExactPowers.scale] at t
  linarith only [t,c]

theorem edge (a : 0 ≤ cos x) (b : 0 ≤ cos y)
    (eq : coord x + coord y = coord u + coord v) (h : 0 ≤ gap x y u v) :
    dipole u v + 116/100 * gap x y u v ≤ dipole x y := by
  obtain ⟨i,c⟩ := integrate terms (by simp [terms])
  have e : (∫ s in Ioi 0, density s * series terms (exp (-s))) *
      (2 * gap x y u v) ≤ 2*(dipole x y-dipole u v) := by
    rw [← integral_mul_const,← FourierSquare.integrated]
    refine integral_mono_ae (i.mul_const _) (FourierSquare.integrable x y u v) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    rw [FourierSquare.factorization hs,mul_assoc,expansion]
    exact mul_le_mul_of_nonneg_left (compare (exp_pos _)
      (exp_lt_one_iff.mpr (neg_neg_of_pos hs)) a b eq h) (density_nn hs)
  rw [c] at e
  linarith only [e,mul_le_mul_of_nonneg_right constant.le h]

end Dipolar.QuarterEdge
