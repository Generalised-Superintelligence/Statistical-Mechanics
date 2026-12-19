module

public import Dipolar.LengthProfile

/-!
# Which lengths on the wider stripe lie below the narrow minimum?
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open Dipolar.RunEnergy (U tail)
open Dipolar.RunLength (E first)
open Dipolar.RunSeries (line)
open Dipolar.FoldedRotation (wave UniformLaw)
open scoped Classical
open Dipolar.LengthScale
open Dipolar.RunRemainder (constant R exact_energy)
open Dipolar.LengthProfile (profile weight)
namespace Dipolar.LengthWindow

variable {h n : ℕ} {J : ℝ}

theorem shift (h : ℕ) : center (h+1) = center h + a := by
  simp [center,mul_add]

theorem wide (l : 500 ≤ center h) : 500 ≤ center (h+1) := by
  rw [shift]
  linarith [pos]

private lemma budget {r s n : ℝ} (hs : 500 ≤ s) (e : r = s+a)
    (hn : 0 < n) (u : n ≤ 5*r) :
    weight r n * (16/s^3) ≤ 48 := by
  have p : 0 < s := by linarith
  have j : 0 < r := by linarith [pos]
  have g : r ≤ (101/100)*s := by linarith [slope.2]
  have f : r^2*n ≤ ((101/100)*s)^2 * (5*((101/100)*s)) := by gcongr; linarith
  unfold weight
  field_simp
  linarith only [f,pow_pos p 3]

private lemma change {r s n : ℝ} (hs : 500 ≤ s) (e : r = s+a) (J : ℝ) :
    |weight r n * (profile J r - profile J s) + 2*a*s| ≤ 3 * |n-r| + 5 := by
  have p : 0 < s := by linarith
  have j : 0 < r := by linarith [pos]
  have v := pos
  have l : r ≤ s+1 := by linarith [slope.2]
  have t : 2*a*r/s ≤ 3 := by
    rw [div_le_iff₀ p]
    nlinarith [slope.2]
  have q : 2*a^2*(r+s)/s ≤ 5 := by
    rw [div_le_iff₀ p]
    have A : a^2 ≤ 1 := by nlinarith [slope.2]
    nlinarith [mul_le_mul_of_nonneg_right A (show 0 ≤ r+s by positivity)]
  have d : weight r n * (profile J r - profile J s) + 2*a*s =
      -(2*a*r/s*(n-r) + 2*a^2*(r+s)/s) := by
    unfold weight profile
    field_simp
    rw [e]
    ring
  rw [d,abs_neg]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (show 0 < 2*a*r/s by positivity),
    abs_of_pos (show 0 < 2*a^2*(r+s)/s by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_right t (abs_nonneg _)) q

theorem coarse (l : 500 ≤ center h) (p : 0 < n)
    (e : U (h+1) J n ≤ E h J) :
    center (h+1) ≤ 5*n ∧ (n:ℝ) ≤ 5*center (h+1) := by
  have sp : 0 < center h := by linarith
  have rp : 0 < center (h+1) := by linarith [wide l]
  have t := (abs_le.mp (LengthProfile.optimum l J)).2
  have k : 4 / center h + 16/(center h)^3 ≤ 5 / center (h+1) := by
    have f : center (h+1) ≤ center h + 1 := by rw [shift]; linarith [slope.2]
    apply le_trans _ (div_le_div_of_nonneg_left (by norm_num) rp f)
    field_simp
    have c := mul_le_mul_of_nonneg_right l (sq_nonneg (center h))
    nlinarith
  have m : U (h+1) J n - constant J ≤ 5 / center (h+1) := by
    unfold profile at t
    linarith only [e,k,t]
  obtain ⟨a,b⟩ := LengthProfile.envelope (wide l) p J
  constructor
  · have f := a.trans m
    field_simp at f
    linarith only [f]
  · have f := b.trans m
    field_simp at f
    linarith only [f]

theorem estimate (l : 500 ≤ center h) (p : 0 < n)
    (lo : center (h+1) ≤ 5*n) (hi : (n:ℝ) ≤ 5*center (h+1)) (J : ℝ) :
    |weight (center (h+1)) n * (U (h+1) J n - E h J) -
      (((n:ℝ)-center (h+1))^2 - 2*a*center h)| ≤ 3 * |(n:ℝ)-center (h+1)| + 66 := by
  have j := (abs_le.mp (LengthProfile.quadratic (wide l) p lo hi le_rfl J))
  have t := (LengthProfile.optimum l J)
  have g := LengthProfile.weight_pos (show 0 < center (h+1) by linarith [wide l]) p
  have d := (mul_le_mul_of_nonneg_left t g.le).trans
    (budget l (shift h) (by positivity) hi)
  have k := abs_le.mp (change (n := n) l (shift h) J)
  rw [← abs_of_pos g,← abs_mul,abs_le] at d
  rw [abs_le]
  constructor <;> linarith only [j,k,d]

def radius (h : ℕ) := a*√(2*h)

theorem size (h : ℕ) : radius h ^ 2 = 2*a*center h := by
  rw [radius,center,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem limits (l : 500 ≤ center h) :
    20 ≤ radius h ∧ radius h ≤ center (h+1)/2 := by
  have d : 0 ≤ radius h := mul_nonneg pos.le (sqrt_nonneg _)
  have m := mul_le_mul_of_nonneg_right slope.1.le (show 0 ≤ center h by linarith)
  have n := mul_le_mul_of_nonneg_right slope.2.le (show 0 ≤ center h by linarith)
  rw [shift]
  constructor <;> nlinarith only [l,d,m,n,size h,pos]

theorem inside (l : 500 ≤ center h) (e : |(n:ℝ)-center (h+1)| ≤ radius h - 4) (J : ℝ) :
    0 < n ∧ U (h+1) J n < E h J := by
  have q := limits l
  have b := wide l
  obtain ⟨lo,hi⟩ := abs_le.mp e
  have p : 0 < n := by exact_mod_cast (show (0:ℝ)<n by linarith)
  refine ⟨p,sub_neg.mp (neg_of_mul_neg_right ?_ (LengthProfile.weight_pos
    (by linarith : 0 < center (h+1)) p).le)⟩
  have t := (abs_le.mp (estimate l p (by linarith) (by linarith) J)).2
  rw [← size] at t
  have g := mul_le_mul_of_nonneg_right e (add_nonneg
    (abs_nonneg _) (show 0 ≤ radius h by linarith) :
      0 ≤ |(n:ℝ)-center (h+1)| + radius h)
  nlinarith only [t,g,q.1,abs_nonneg ((n:ℝ)-center (h+1)),sq_abs ((n:ℝ)-center (h+1))]

theorem outside (l : 500 ≤ center h) (p : 0 < n) (e : U (h+1) J n ≤ E h J) :
    |(n:ℝ)-center (h+1)| ≤ radius h + 4 := by
  have q := limits l
  have b := wide l
  obtain ⟨lo,hi⟩ := coarse l p e
  have t := (abs_le.mp (estimate l p lo hi J)).1
  have g := mul_nonpos_of_nonneg_of_nonpos (LengthProfile.weight_pos
    (by linarith : 0 < center (h+1)) p).le (sub_nonpos.mpr e)
  rw [← size] at t
  by_contra! r
  have z := mul_le_mul_of_nonneg_right r.le (add_nonneg
    (abs_nonneg _) (show 0 ≤ radius h by linarith) :
      0 ≤ |(n:ℝ)-center (h+1)| + radius h)
  nlinarith only [t,g,z,q.1,abs_nonneg ((n:ℝ)-center (h+1)),sq_abs ((n:ℝ)-center (h+1))]

end Dipolar.LengthWindow
