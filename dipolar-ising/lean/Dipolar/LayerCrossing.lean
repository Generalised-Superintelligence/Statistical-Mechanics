module

public import Dipolar.LayerPrice
public import Dipolar.WideControl
public import Dipolar.ExchangeTest

/-!
# A uniform enclosure for the exchange at a width crossing
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.HermiteWeights Dipolar.WideEnclosure
open Dipolar.WidePowers (dim)
open Dipolar.TailMoments (width)
open Dipolar.FirstBand (s)
open scoped Classical
namespace Dipolar.LayerCrossing

def S (h : ℕ) := ∑ i ∈ short h, H h i * i
def L (h : ℕ) := ∑ i ∈ long h, H h i * i

variable {h n : ℕ}

theorem identity (p : 1 ≤ h) : s h = S h - L h := by
  rw [← StripeContact.calibrated p,HermiteWeights.split,S,L]
  ring

theorem between (p : 1 ≤ n) (l : n ≤ h) (a : 20 ≤ h) :
    2/(n:ℝ)^2 - (151/100)/(width h)^2 ≤ H h n := by
  have b := grid p l
  have t := (ProfileBounds.size b.1.le b.2).2.1
  have f := (abs_le.mp (short_estimate a p l)).1
  have z := dim h
  have g : (0:ℝ) < n := by exact_mod_cast p
  apply le_trans _ (sub_nonneg.mp (satellite h p).1)
  rw [A,loc,div_pow,div_div_eq_mul_div] at f
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  unfold loc at t
  field_simp at f ⊢
  linarith only [f,mul_le_mul_of_nonneg_left t (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]

theorem distant (p : 1 ≤ n) (l : n ≤ h) (a : 20 ≤ h) :
    H h (2*h+1-n) ≤ (101/100) * loc h n / (width h)^2 := by
  have b := grid p l
  have t := (ProfileBounds.size b.1.le b.2).2.2.2
  have f := (abs_le.mp (WideControl.long_error a p l)).2
  have z := dim h
  rw [le_div_iff₀ (by positivity)]
  linarith only [t,f,b.1]

theorem far (a : 20 ≤ h) (i : ℕ) (e : i ∈ long h) :
    H h i * i ≤ (101/100)/width h := by
  obtain ⟨u,v⟩ := mem_Ico.mp e
  let n := 2*h+1-i
  have t := distant (by unfold n;omega : 1 ≤ n) (by unfold n;omega) a
  rw [show 2*h+1-n = i by unfold n;omega] at t
  have p : (i:ℝ) + n = 2 * width h := by
    have q : i+n = 2*h+1 := by unfold n; omega
    have r : (i:ℝ)+n = ↑(2*h+1:ℕ) := by exact_mod_cast q
    push_cast at r
    unfold width;linarith
  have z := dim h
  refine le_trans (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg i)) ?_
  unfold loc
  field_simp
  nlinarith only [sq_nonneg ((i:ℝ)-n),congrArg (fun x : ℝ => x^2) p]

theorem long_bound (a : 20 ≤ h) : L h ≤ 101/100 := by
  apply le_trans (sum_le_sum (s:=long h) (fun i e => far a i e))
  rw [sum_const,nsmul_eq_mul,long,Nat.card_Ico,show 2*h+1-(h+1)=h by omega]
  have z := dim h
  field_simp
  unfold width;linarith

theorem initial (h : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ short h, f n = ∑ k ∈ range h, f (k+1) := by
  rw [short,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ => by rw [Nat.add_comm]

theorem first (h : ℕ) : ∑ n ∈ short h, (n:ℝ) = h*(h+1:ℝ)/2 := by
  rw [initial]
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih];push_cast;ring

theorem harmonic (h : ℕ) : ∑ n ∈ short h, 2/(n:ℝ) = 2*LayerPrice.H h := by
  rw [initial,LayerPrice.H,mul_sum]
  exact sum_congr rfl fun i _ => by simp [div_eq_mul_inv]

theorem lower (a : 20 ≤ h) : 2 * LayerPrice.H h - 177/100 ≤ s h := by
  have c (n : ℕ) (e : n ∈ short h) :
      2/(n:ℝ) - (151/100)/(width h)^2 * n ≤ H h n * n := by
    obtain ⟨p,l⟩ := mem_Ico.mp e
    have t := mul_le_mul_of_nonneg_right (between p (by omega) a) (Nat.cast_nonneg n)
    rw [sub_mul,show 2 / (n:ℝ)^2 * n = 2/(n:ℝ) by
      have z : (0:ℝ) < n := by exact_mod_cast p
      field_simp] at t
    exact t
  have z := dim h
  have f := sum_le_sum (s:=short h) c
  rw [sum_sub_distrib,harmonic,← mul_sum,first] at f
  have t : (151/100)/(width h)^2 * ((h:ℝ)*(h+1)/2) ≤ 151/200 := by
    field_simp;unfold width;nlinarith
  rw [identity (by omega),S]
  linarith only [f,t,long_bound a]

theorem coefficient (h : ℕ) (p : 1 ≤ n) :
    H h n ≤ 2 / (n:ℝ)^2 + 1/40 * (1/(400:ℝ)^(n-1)) := by
  have i : EdgeAverage.Average (fun r => raw h n r * (-1)) (H h n * (-1)) :=
    (EdgeAverage.weight h n p).mul (-1)
  have e := EdgeMean.lower (b:= -(1/(400:ℝ)^(n-1))) i.1
    ((ZeroMode.power (n-1)).smul (-1))
    (fun r a _ => by
      rw [neg_one_mul,mul_neg_one,neg_le_neg_iff]
      exact EdgeIntervals.crude p a h)
    (fun r a v => by
      rw [mul_neg_one,neg_le_neg_iff,← one_pow (n-1),← div_pow]
      exact (EdgeIntervals.crude p a h).trans (pow_le_pow_left₀ a.le v _))
  rw [i.2,Nat.cast_sub p,Nat.cast_one,sub_add_cancel] at e
  have k := mul_le_mul_of_nonneg_right TransverseTail.first.2.le
    (by positivity : 0 ≤ 1/(400:ℝ)^(n-1))
  linarith only [e,k]

theorem satellite_fee (k : ℕ) : (k+1:ℝ) * (1/400^k:ℝ) ≤ (1/2:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ,← div_div]
    linarith only [ih,show (0:ℝ) ≤ k * (1/400^k) by positivity,
        show (0:ℝ) ≤ 1/400^k by positivity]

theorem upper (p : 1 ≤ h) : s h ≤ 2 * LayerPrice.H h + 1/20 := by
  have g : 0 ≤ L h := sum_nonneg fun i e =>
    mul_nonneg (HermiteWeights.positive h (by have := mem_Ico.mp e;omega)) (by positivity)
  have t (k : ℕ) : H h (k+1) * (↑(k+1:ℕ):ℝ) ≤
      2/(↑(k+1:ℕ):ℝ) + 1/40*(1/2:ℝ)^k := by
    have f := mul_le_mul_of_nonneg_right (coefficient h (Nat.succ_pos k))
      (Nat.cast_nonneg (α:=ℝ) (k+1))
    rw [add_mul,show 2/(↑(k+1:ℕ):ℝ)^2 * (↑(k+1:ℕ):ℝ) = 2/(↑(k+1:ℕ):ℝ) by field_simp,
      Nat.succ_sub_one,Nat.cast_succ] at f
    rw [Nat.cast_succ]
    linarith only [f,satellite_fee k]
  have u := sum_le_sum (s:=range h) (fun k _ => t k)
  have v : ∑ k ∈ range h, (1/2:ℝ)^k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,div_neg]
    linarith only [show (0:ℝ) ≤ (1/2:ℝ)^h by positivity]
  rw [sum_add_distrib,← mul_sum,← initial h (fun n => 2/(n:ℝ)),harmonic] at u
  rw [identity p,S,initial]
  linarith only [g,u,v]

end Dipolar.LayerCrossing
