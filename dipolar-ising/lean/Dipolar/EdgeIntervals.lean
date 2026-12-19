module

public import Dipolar.RationalMoments
public import Dipolar.Quadrature

/-!
# Certified intervals for the physical coefficients

The estimate on the central frequency uses one common reciprocal.
On the other frequencies the nth coefficient lies in [0,r^(n−1)].
The same reciprocal gives a global lower bound for the axial
remainder after factoring out the two contact polynomials.
-/

@[expose] public section
noncomputable section
open Real Dipolar.HermiteWeights Dipolar.RationalMoments Dipolar.ZeroMode
open Dipolar.HermiteEdge
open Dipolar.Reciprocal (eval certified denominator)

namespace Dipolar.EdgeIntervals

def unit : ℕ := 1000000
def low : ℕ := Reciprocal.floor
def high : ℕ := Reciprocal.ceil
def valid (a : List ℤ) (h : ℕ) := certified h a = true ∧ 4*h+4+a.length ≤ cap

variable {a : List ℤ} {h n : ℕ} {r : ℝ}

theorem low_pos : 0 < (low:ℝ) := by norm_num [low,Reciprocal.floor]
theorem high_pos : 0 < (high:ℝ) := by norm_num [high,Reciprocal.ceil]

theorem row_identity (w : 1 ≤ n) (r : ℝ) (i j : ℕ) :
    row n i j r * r = r^i * HermiteWeights.block r j n := by
  unfold row HermiteWeights.block
  split
  · rw [sub_mul,← pow_succ,← pow_succ,Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega),SineBlock.coeff,mul_sub,← pow_add,← pow_add,
      show i+2*j-n=i+(2*j-n) by omega]
  · ring

theorem identity (w : 1 ≤ n) (p : 0 < r) :
    terms h n r * eval a r * (1+r)^2 = raw h n r * (eval a r * denominator h r) := by
  have f : 0 < scale h r := zero_lt_one.trans_le (scale_ge _ p.le)
  have t : terms h n r * r = HermiteWeights.block r (2*h+1) n +
      2*r^h*HermiteWeights.block r (h+1) n + 2*r^(h+1)*HermiteWeights.block r h n := by
    unfold terms
    rw [add_mul,add_mul,row_identity w,mul_assoc 2,mul_assoc 2 _ r,
      row_identity w,row_identity w]
    ring
  rw [raw,← t,denominator]
  field_simp

theorem crude (w : 1 ≤ n) (p : 0 < r) (h : ℕ) :
    raw h n r ≤ r^(n-1) := by
  have f : 0 < scale h r := zero_lt_one.trans_le (scale_ge _ p.le)
  have l (j : ℕ) : HermiteWeights.block r j n ≤ r^n := by
    unfold HermiteWeights.block
    split
    · exact sub_le_self _ (pow_nonneg p.le _)
    · positivity
  have t : 1+2*r^h+2*r^(h+1) ≤ scale h r := by
    rw [scale]
    have g : 0 ≤ (1+r^h)^2-1 := by nlinarith [pow_nonneg p.le h]
    have k : 0 ≤ (1+r^(h+1))^2-1 := by nlinarith [pow_nonneg p.le (h+1)]
    linarith only [mul_nonneg g k,sq_nonneg (r^h),sq_nonneg (r^(h+1))]
  rw [raw,div_le_iff₀ (by positivity),← mul_assoc,← pow_succ,Nat.sub_add_cancel w]
  linarith only [l (2*h+1),mul_le_mul_of_nonneg_left (l (h+1)) (by positivity : 0 ≤ 2*r^h),
    mul_le_mul_of_nonneg_left (l h) (by positivity : 0 ≤ 2*r^(h+1)),
    mul_le_mul_of_nonneg_left t (pow_nonneg p.le n)]

theorem integrated (v : valid a h) (w : 1 ≤ n) :
    (entry a h n:ℝ) / common / high ≤ H h n ∧
      H h n ≤ (entry a h n:ℝ) / common / low + 5/(400:ℝ)^(n-1) := by
  have ht := line n v.2
  have d (r : ℝ) (p : 0 < r) (q : r < 1) :=
    (HermiteWeights.bounded h p q w).1
  constructor
  · have e := EdgeMean.lower (b:=0) (HermiteWeights.integrable h w) (ht.smul (1/high))
      (fun r p q => by
        rw [identity w p,one_div,inv_mul_le_iff₀ high_pos]
        have t := (Reciprocal.bound v.1 p q).2
        rw [mul_comm (high:ℝ)]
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
    have k := mul_le_mul_of_nonneg_right Quadrature.crude (by positivity :
      0 ≤ 1/(400:ℝ)^(n-1))
    simp only [div_eq_mul_inv] at e k ⊢
    linarith only [e,k]

theorem remainder (v : valid a h) (w : 1 ≤ h) (x : ℝ) :
    (radial a h:ℝ) / common / high * nodes h x ≤ StripeContact.R h x := by
  have ht := (RationalMoments.rest v.2).smul (nodes h x / high)
  have k := HermiteEdge.nonnegative h x
  have e := EdgeMean.lower (b:=0) (StripeContact.integrated w x).1 ht
    (fun r p q => by
      have t : 0 ≤ 2*r^(2*h)*(1-r^2) := mul_nonneg (by positivity) (by nlinarith)
      have f : 0 < scale h r := zero_lt_one.trans_le (scale_ge _ p.le)
      have j : 0 < denominator h r := by unfold denominator;positivity
      have b : eval a r / high ≤ 1 / denominator h r := by
        rw [div_le_div_iff₀ high_pos j,one_mul]
        exact (Reciprocal.bound v.1 p q).2
      have i : 0 < scale h r*(1-2*r*cos x+r^2) :=
        mul_pos f (EdgeSeries.denominator p q (cos_le_one x))
      have m : scale h r*(1-2*r*cos x+r^2) ≤ denominator h r := by
        apply mul_le_mul_of_nonneg_left _ f.le
        nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos x) p.le]
      rw [HermiteEdge.rest,← pow_mul,show h*2=2*h by omega]
      calc
        _ = 2*r^(2*h)*(1-r^2)*nodes h x * (eval a r / high) := by ring
        _ ≤ 2*r^(2*h)*(1-r^2)*nodes h x * (1 / (scale h r*(1-2*r*cos x+r^2))) :=
          mul_le_mul_of_nonneg_left (b.trans (one_div_le_one_div_of_le i m)) (mul_nonneg t k)
        _ = _ := by ring)
    (fun r p q => HermiteEdge.lower h x p (by linarith))
  rw [mul_zero,add_zero] at e
  convert e using 1
  · ring
  · rfl

def check (a : List ℤ) (h n : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (↑(p.1 * common * high) ≤ (unit:ℤ) * entry a h n) &&
  decide ((unit:ℤ) * entry a h n * 400^(n-1) + ↑(unit * 5 * (common * low)) ≤
    (p.2:ℤ) * (common * low:ℤ) * 400^(n-1))

def checkRest (a : List ℤ) (h b : ℕ) : Bool :=
  decide (↑(b * common * high) ≤ (unit:ℤ) * radial a h)

theorem enclosure (v : valid a h) (w : 1 ≤ n) {p : ℕ × ℕ} (e : check a h n p = true) :
    (p.1:ℝ) ≤ unit * H h n ∧ unit * H h n ≤ (p.2:ℝ) := by
  obtain ⟨j,k⟩ := integrated v w
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at e
  have b := common_pos
  have u := high_pos
  have t := low_pos
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ (unit:ℝ)))
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ u,le_div_iff₀ b,mul_right_comm]
    exact_mod_cast e.1
  · refine le_trans (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (unit:ℝ))) ?_
    have g : (unit:ℝ) * entry a h n * 400^(n-1) + unit * 5 * ((common:ℝ) * low) ≤
        (p.2:ℝ) * ((common:ℝ) * low) * 400^(n-1) := by exact_mod_cast e.2
    rw [div_div]
    field_simp
    linarith only [g]

theorem axial (v : valid a h) (w : 1 ≤ h) {b : ℕ} (e : checkRest a h b = true) (x : ℝ) :
    (b:ℝ) * nodes h x ≤ unit * StripeContact.R h x := by
  have t := high_pos
  have c := common_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (remainder v w x) (by positivity : 0 ≤ (unit:ℝ)))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (nonnegative _ _)
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ t,le_div_iff₀ c,mul_right_comm]
  exact_mod_cast of_decide_eq_true e

abbrev Table := List (ℕ × ℕ)

def atIndex (z : Table) (n : ℕ) := z[n-1]?.getD (0,0)
def checkRows (a : List ℤ) (h : ℕ) (z : Table) : ℕ → Bool
  | 0 => true
  | n+1 => check a h (n+1) (atIndex z (n+1)) && checkRows a h z n

def certify (a : List ℤ) (h : ℕ) (z : Table) (b : ℕ) : Bool :=
  decide (1 ≤ h) && certified h a && decide (4*h+4+a.length ≤ cap) &&
    checkRest a h b && checkRows a h z (2*h)

structure Verified (h : ℕ) (z : Table) (b : ℕ) : Prop where
  width : 1 ≤ h
  edge : ∀ x : ℝ, (b:ℝ) * nodes h x ≤ unit * StripeContact.R h x
  weights : ∀ n, 1 ≤ n → n ≤ 2*h → ((atIndex z n).1:ℝ) ≤ unit * H h n ∧
    unit * H h n ≤ ((atIndex z n).2:ℝ)

theorem checked {z : Table} {b : ℕ} (e : certify a h z b = true) : Verified h z b := by
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨w,t⟩,d⟩,p⟩,r⟩ := e
  have v : valid a h := ⟨t,d⟩
  refine ⟨w,axial v w p,?_⟩
  intro n i j
  apply enclosure v i
  suffices g : ∀ m, n ≤ m → checkRows a h z m = true → check a h n (atIndex z n) = true from
    g _ j r
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro l e
    rw [checkRows,Bool.and_eq_true] at e
    rcases l.eq_or_lt with rfl|u
    · exact e.1
    · exact ih (by omega) e.2

end Dipolar.EdgeIntervals
