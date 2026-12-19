module

public import Dipolar.MixedSymbol

/-!
# A lower polynomial for the heat difference at a quarter turn

The multipliers have period four. Starting at mode seven, the two
positive terms in each block dominate its negative term. A tangent
line to the square then gives a signed polynomial valid at every time.
-/

@[expose] public section
noncomputable section
open Real Dipolar.PlaneKernel Dipolar.GaussianProduct Dipolar.MixedSymbol
namespace Dipolar.QuarterTurn

def weight (j : ℕ) := delta j (π/2)
def term (q : ℝ) (j : ℕ) := q^(j^2) * weight j
def block (f : ℕ → ℝ) (k : ℕ) := f (2*k) + f (2*k+1)

theorem doubled {s : ℝ} (hs : 0 < s) :
    Summable (term (exp (-s))) ∧ difference s (π/2) = 2 * ∑' j, term (exp (-s)) j := by
  let f := fun j : ℤ => gaussian (exp (-s)) j * delta j (π/2)
  have a (n : ℕ) : f n = term (exp (-s)) n := by simp [f,gaussian,term,weight]
  have b (n : ℕ) : f (-(n:ℤ)) = term (exp (-s)) n := by
    rw [← a]
    simp [f,gaussian,delta,neg_mul]
  have h : HasSum f (difference s (π/2)) := diff_series hs _
  have s₁ : Summable (fun n : ℕ => f n) := h.summable.comp_injective Nat.cast_injective
  have s₂ : Summable (fun n : ℕ => f (-(n:ℤ))) :=
    h.summable.comp_injective (neg_injective.comp Nat.cast_injective)
  have e := Summable.tsum_of_nat_of_neg (f := f) s₁ s₂
  simp_rw [a,b] at e
  refine ⟨s₁.congr a,?_⟩
  rw [← h.tsum_eq,e,two_mul,show f 0 = 0 by simp [f,delta],sub_zero]

theorem period (n r : ℕ) : weight (4*n+r) = weight r := by
  simp only [weight,delta,Int.cast_natCast]
  push_cast
  rw [show (4*(n:ℝ)+r)*(π/2) = r*(π/2) + n*(2*π) by ring,
    show (4*(n:ℝ)+r)*π = r*π + ((2*n:ℕ):ℝ)*(2*π) by push_cast; ring,
    cos_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]

theorem initial : weight 0 = 0 ∧ weight 1 = 1 ∧ weight 2 = -2 ∧ weight 3 = 1 := by
  simp only [weight,delta,Int.cast_natCast,Real.cos_nat_mul_pi]
  norm_num [show 2*(π/2) = π by ring,show 3*(π/2) = -(π/2)+2*π by ring,
    cos_add_two_pi]

theorem group {f : ℕ → ℝ} (s : Summable f) :
    Summable (block f) ∧ ∑' n, f n = ∑' n, block f n := by
  have e : Summable (fun k : ℕ => f (2*k)) := s.comp_injective (by intro i j h; omega)
  have o : Summable (fun k : ℕ => f (2*k+1)) := s.comp_injective (by
    intro i j h; change 2*i+1 = 2*j+1 at h; omega)
  exact ⟨e.add o,(HasSum.even_add_odd (f := f) e.hasSum o.hasSum).tsum_eq.trans
    (e.tsum_add o).symm⟩

theorem four {q : ℝ} (p : 0 ≤ q) (u : q ≤ 1) (k : ℕ) :
    0 ≤ block (block (fun j => term q (j+7))) k := by
  obtain ⟨a,b,c,d⟩ := initial
  have r (m : ℕ) (h : m ≤ 4*k+10) : q^((4*k+10)^2) ≤ q^(m^2) :=
    pow_le_pow_of_le_one p u (Nat.pow_le_pow_left h _)
  simp only [block,term]
  rw [show 2*(2*k)+7 = 4*k+7 by omega,show 2*(2*k)+1+7 = 4*k+8 by omega,
    show 2*(2*k+1)+7 = 4*k+9 by omega,show 2*(2*k+1)+1+7 = 4*k+10 by omega,
    period,period,period,period,period 1 3,period 2 0,period 2 1,period 2 2,a,b,c,d]
  linarith only [r (4*k+7) (by omega),r (4*k+9) (by omega)]

def lower (q : ℝ) := 2*(q-2*q^4+q^9+q^25-2*q^36)
def tangent (q : ℝ) := 2*q*(1-q^3)^2*(1-q^6)

theorem truncate {s : ℝ} (hs : 0 < s) : lower (exp (-s)) ≤ difference s (π/2) := by
  obtain ⟨sm,e⟩ := doubled hs
  let f := fun j => term (exp (-s)) (j+7)
  have st : Summable f := (summable_nat_add_iff 7).mpr sm
  have nn : 0 ≤ ∑' n, f n := by
    rw [(group st).2,(group (group st).1).2]
    exact tsum_nonneg (four (exp_pos _).le (exp_le_one_iff.mpr (by linarith)))
  obtain ⟨a,b,c,d⟩ := initial
  rw [e,← sm.sum_add_tsum_nat_add 7]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right nn) (by norm_num : (0:ℝ)≤2))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,term,period 1 2,period 1 1,period 1 0,
    a,b,c,d,lower]
  apply le_of_eq
  ring

theorem minorant {s : ℝ} (hs : 0 < s) :
    tangent (exp (-s)) * (2 * lower (exp (-s)) - tangent (exp (-s))) ≤
      difference s (π/2)^2 := by
  have u : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have p : 0 ≤ tangent (exp (-s)) := mul_nonneg (by positivity)
    (sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le u))
  linarith only [mul_le_mul_of_nonneg_left (truncate hs) p,
    sq_nonneg (difference s (π/2) - tangent (exp (-s)))]

end Dipolar.QuarterTurn
