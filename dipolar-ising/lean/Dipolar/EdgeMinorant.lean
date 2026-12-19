module

public import Dipolar.AngularProduct
public import Dipolar.QuarterIntegral

/-!
# Integrating the slope of the first pair of Jacobi factors

A polynomial approximation to θ(π)/(1-q)^4 enters only as a test
function in the inequality (u-v)^2 ≥ 0. Its error need not be
estimated. The remaining coefficients have a signed integer certificate.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open Dipolar.AngularProduct Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.ExactPowers Dipolar.QuarterIntegral Dipolar.PlaneKernel

namespace Dipolar.EdgeMinorant

def term (q : ℝ) (j : ℕ) := q^(j^2) * (-1:ℝ)^j
def approx (q : ℝ) := 1 + 2*(-q + q^4 - q^9 + q^16 - q^25)
def test (q : ℝ) := (1-q)*(1+5*q)
def floorPoly (q : ℝ) := 8*q^2 * test q * (2*approx q - test q * (1-q)^4)

variable {q x y u v : ℝ}

theorem symmetry (p : 0 < q) (lt : q < 1) :
    Summable (term q) ∧ theta q π = 2 * ∑' j, term q j - 1 := by
  let f := fun j : ℤ => gaussian q j * cos (j*π)
  have a (n : ℕ) : f n = term q n := by simp [f,gaussian,term,cos_nat_mul_pi]
  have b (n : ℕ) : f (-(n:ℤ)) = term q n := by
    rw [← a]
    simp [f,gaussian,neg_mul]
  have h : Summable f := cosine_sum (gaussian_sum p lt) _
  have s₁ : Summable (fun n : ℕ => f n) := h.comp_injective Nat.cast_injective
  have s₂ : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    h.comp_injective (neg_injective.comp Nat.cast_injective)
  have e := Summable.tsum_of_nat_of_neg (f := f) s₁ s₂
  simp_rw [a,b] at e
  refine ⟨s₁.congr a,?_⟩
  change ∑' j, f j = _
  rw [e,two_mul,show f 0 = 1 by simp [f,gaussian]]

theorem alternating (p : 0 < q) (lt : q < 1) : approx q ≤ theta q π := by
  obtain ⟨sm,e⟩ := symmetry p lt
  let f := fun j => term q (j+6)
  have st : Summable f := (summable_nat_add_iff 6).mpr sm
  have nn : 0 ≤ ∑' n, f n := by
    rw [(QuarterTurn.group st).2]
    apply tsum_nonneg
    intro k
    have u : q^((2*k+1+6)^2) ≤ q^((2*k+6)^2) :=
      pow_le_pow_of_le_one p.le lt.le (Nat.pow_le_pow_left (by omega) _)
    simp only [QuarterTurn.block,f,term]
    rw [pow_add (-1:ℝ) (2*k) 6,pow_add (-1:ℝ) (2*k+1) 6,pow_succ (-1:ℝ) (2*k),
      pow_mul (-1:ℝ) 2 k]
    norm_num
    linarith only [u]
  rw [e,← sm.sum_add_tsum_nat_add 6]
  have r : approx q = 2 * ∑ j ∈ Finset.range 6, term q j - 1 := by
    norm_num [Finset.sum_range_succ,approx,term]
    ring
  rw [r]
  change _ ≤ 2 * (_ + ∑' n, f n) - 1
  linarith only [nn]

theorem tangent (p : 0 < q) (lt : q < 1) :
    floorPoly q * (1-q)^4 ≤ 8*q^2 * theta q π ^ 2 := by
  have b := mul_le_mul_of_nonneg_right (alternating p lt)
    (show 0 ≤ test q * (1-q)^4 by unfold test; have := sub_pos.mpr lt; positivity)
  rw [floorPoly,mul_assoc (8*q^2),mul_assoc (8*q^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [b,sq_nonneg (theta q π - test q * (1-q)^4)]

theorem compare (p : 0 < q) (lt : q < 1) (eq : coord x + coord y = coord u + coord v)
    (h : 0 ≤ gap x y u v) :
    floorPoly q * (2 * gap x y u v) ≤ theta q x * theta q y - theta q u * theta q v := by
  apply le_of_mul_le_mul_left _ (pow_pos (sub_pos.mpr lt) 4)
  linarith only [AngularProduct.product p lt eq h,
    mul_le_mul_of_nonneg_right (tangent p lt) h]

def powers : List Term :=
  [(2,8), (4,-48), (5,320), (6,-1488), (7,2976), (8,-2688), (9,1120), (10,-200),
   (11,-32), (12,-128), (13,160), (18,32), (19,128), (20,-160), (27,-32), (28,-128), (29,160)]

set_option maxHeartbeats 1000000 in
theorem expand (q : ℝ) : series powers q = floorPoly q := by
  norm_num [series,powers,floorPoly,test,approx]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lower : 82/100 < value powers := by
  have a : 820000000 < certificate powers := by decide +kernel
  have b := bound powers
  have c : (820000000:ℝ) < certificate powers := by exact_mod_cast a
  norm_num [ExactPowers.scale] at b
  linarith only [b,c]

theorem integrated :
    IntegrableOn (fun t => density t * floorPoly (exp (-t))) (Ioi 0) ∧
      82/100 < ∫ t in Ioi 0, density t * floorPoly (exp (-t)) := by
  have p : ∀ e ∈ powers, 0 < e.1 := by simp [powers]
  obtain ⟨i,e⟩ := QuarterIntegral.integrate _ p
  simp_rw [expand] at i e
  exact ⟨i,e.symm ▸ lower⟩

end Dipolar.EdgeMinorant
