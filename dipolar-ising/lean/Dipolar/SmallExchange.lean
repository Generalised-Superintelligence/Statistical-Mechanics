module

public import Dipolar.StencilCutoff
public import Dipolar.SmallScan
public import Dipolar.FiniteWeights

/-!
# Upper exchange bounds using the mass off the central interval
-/

@[expose] public section
noncomputable section
open Finset Real Dipolar.HermiteWeights Dipolar.RationalMoments Dipolar.ZeroMode
open Dipolar.HermiteEdge Dipolar.FiniteWeights Dipolar.EdgeIntervals
open Dipolar.Reciprocal (eval certified denominator)
open Dipolar.FirstBand (s)
open Dipolar.RunLength (E)
open Dipolar.SmallScan (limit)
namespace Dipolar.SmallExchange

variable {a : List ℤ} {h n : ℕ} {r : ℝ}

theorem integrated (v : valid a h) (w : 1 ≤ n) :
    (entry a h n:ℝ) / common / EdgeIntervals.high ≤ H h n ∧
      H h n ≤ (entry a h n:ℝ) / common / low + (1/40)/(400:ℝ)^(n-1) := by
  have ht := line n v.2
  have d (r : ℝ) (p : 0 < r) (q : r < 1) :=
    (HermiteWeights.bounded h p q w).1
  constructor
  · have e := EdgeMean.lower (b:=0) (HermiteWeights.integrable h w) (ht.smul (1/EdgeIntervals.high))
      (fun r p q => by
        rw [identity w p,one_div,inv_mul_le_iff₀ high_pos]
        have t := (Reciprocal.bound v.1 p q).2
        rw [mul_comm (EdgeIntervals.high:ℝ)]
        exact mul_le_mul_of_nonneg_left t (d _ p q))
      (fun r p u => d _ p (by linarith))
    simpa only [mul_zero,add_zero,one_div,inv_mul_eq_div,H] using e
  · have i : EdgeAverage.Average (fun r => raw h n r * (-1)) (H h n * (-1)) :=
      (EdgeAverage.weight h n w).mul (-1)
    have e := EdgeMean.lower (b:= -(1/(400:ℝ)^(n-1))) i.1 (ht.smul (-(1/low)))
      (fun r p q => by
        rw [identity w p,neg_mul,mul_neg_one,neg_le_neg_iff,one_div,le_inv_mul_iff₀ low_pos,
          mul_comm (low:ℝ)]
        exact mul_le_mul_of_nonneg_left (Reciprocal.bound v.1 p q).1 (d _ p q))
      (fun r p u => by
        rw [mul_neg_one,neg_le_neg_iff,← one_pow (n-1),← div_pow]
        exact (crude w p h).trans (pow_le_pow_left₀ p.le u _))
    rw [i.2] at e
    have k := mul_le_mul_of_nonneg_right (show Periodization.kernel false 1 - 2 ≤ 1/40 by linarith only [TransverseTail.first.2]) (by positivity :
      0 ≤ 1/(400:ℝ)^(n-1))
    simp only [div_eq_mul_inv] at e k ⊢
    linarith only [e,k]

def tight (a : List ℤ) (h n k : ℕ) :=
  decide ((unit:ℤ) * entry a h n * (40*400^(n-1)) + ↑(unit * (common * low)) ≤
    (k:ℤ) * (common * low:ℤ) * (40*400^(n-1)))

theorem hi {k : ℕ} (v : valid a h) (w : 1 ≤ n) (e : tight a h n k = true) :
    unit * H h n ≤ (k:ℝ) := by
  have m := (integrated v w).2
  have p := common_pos
  have t := low_pos
  have u : (unit:ℝ) * entry a h n * (40*400^(n-1)) + unit * ((common:ℝ)*low) ≤
        (k:ℝ) * ((common:ℝ)*low) * (40*400^(n-1)) := by exact_mod_cast of_decide_eq_true e
  refine le_trans (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)) ?_
  rw [div_div]
  field_simp
  linarith only [u]

def bound (z : Table) (i : ℕ) :=
  (atIndex z i).2 - (if i = 1 then 4975000 else if i = 2 then 12437 else 0)

def estimate (h : ℕ) (z : Table) : ℤ :=
  (∑ i ∈ short h, (bound z i:ℤ) * i) - ∑ i ∈ long h, ((atIndex z i).1:ℤ) * i

theorem upper {z : Table} {b : ℕ} (v : Verified h z b) (d : valid a h)
    (e : tight a h 1 (bound z 1) = true) (f : tight a h 2 (bound z 2) = true) :
    unit * s h ≤ (estimate h z:ℝ) := by
  have g (i : ℕ) (t : i ∈ short h) : unit * H h i ≤ (bound z i:ℝ) := by
    by_cases l : i = 1
    · subst i; exact hi d (by decide) e
    by_cases q : i = 2
    · subst i; exact hi d (by decide) f
    simp only [bound,ite_eq_right l,ite_eq_right q,Nat.sub_zero]
    exact (v.weights i (mem_Ico.mp t).1 (by have := (mem_Ico.mp t).2;omega)).2
  have k (i : ℕ) (t : i ∈ long h) := v.weights i (by have := (mem_Ico.mp t).1;omega)
    (by have := (mem_Ico.mp t).2;omega)
  rw [LayerCrossing.identity v.width,LayerCrossing.S,LayerCrossing.L,estimate,
    mul_sub,mul_sum,mul_sum]
  push_cast
  simp only [← mul_assoc]
  exact sub_le_sub (sum_le_sum fun i t => mul_le_mul_of_nonneg_right (g i t) (Nat.cast_nonneg _))
    (sum_le_sum fun i t => mul_le_mul_of_nonneg_right (k i t).1 (Nat.cast_nonneg _))

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def major (h : ℕ) : ℝ := if h = 3 then 2826/1000 else if h = 4 then 3318/1000 else 3714/1000

theorem high_exchange (p : 3 ≤ h) (q : h ≤ 5) : s h ≤ major h := by
  interval_cases h
  · have v : valid approx3 3 := ⟨by decide +kernel,by decide +kernel⟩
    have t := upper data3 v (by decide +kernel) (by decide +kernel)
    have u : estimate 3 weights3 ≤ 2826000 := by decide +kernel
    have z := t.trans (Int.cast_le.mpr u)
    norm_num [unit,major] at z ⊢
    linarith only [z]
  · have v : valid approx4 4 := ⟨by decide +kernel,by decide +kernel⟩
    have t := upper data4 v (by decide +kernel) (by decide +kernel)
    have u : estimate 4 weights4 ≤ 3318000 := by decide +kernel
    have z := t.trans (Int.cast_le.mpr u)
    norm_num [unit,major] at z ⊢
    linarith only [z]
  · have v : valid approx5 5 := ⟨by decide +kernel,by decide +kernel⟩
    have t := upper data5 v (by decide +kernel) (by decide +kernel)
    have u : estimate 5 weights5 ≤ 3714000 := by decide +kernel
    have z := t.trans (Int.cast_le.mpr u)
    norm_num [unit,major] at z ⊢
    linarith only [z]

theorem cutoff (p : 3 ≤ h) (q : h ≤ 5) : unit * E h (s h) < (limit h:ℝ) := by
  have v := high_exchange p q
  have j := StencilBounds.cutoff p
  interval_cases h <;> norm_num [unit,limit,major] at v j ⊢ <;> linarith only [v,j]

end Dipolar.SmallExchange
