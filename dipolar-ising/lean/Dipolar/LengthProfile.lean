module

public import Dipolar.RunExpansion

/-!
# The energy profile on a fixed fraction of the preferred length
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
namespace Dipolar.LengthProfile

def weight (r n : ℝ) := r^2*n/2
def profile (J r : ℝ) := constant J + 4/r

variable {w n : ℕ} {r : ℝ}

theorem weight_pos (hr : 0 < r) (hn : 0 < n) : 0 < weight r n := by
  unfold weight
  positivity

private lemma line_error (h : 500 ≤ center w) :
    |line w - 2/(center w)^2| ≤ 1/(center w)^5 := by
  have p : 0 < center w := by linarith
  have t : center w ≤ (w:ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) slope.2.le
  apply (line_bound (BondRounding.width h)).trans
  gcongr

theorem envelope (h : 500 ≤ center w) (p : 0 < n) (J : ℝ) :
    1/(n:ℝ) ≤ U w J n - constant J ∧ n/(center w)^2 ≤ U w J n - constant J := by
  have v := (TailBarrier.rough p).1
  have m : 1/(center w)^5 ≤ 1/(center w)^2 := by
    have : 1 ≤ center w := by linarith
    gcongr; norm_num
  have l : 1/(center w)^2 ≤ line w := by
    have e := (abs_le.mp (line_error h)).1
    rw [show 2/(center w)^2 = 2*(1/(center w)^2) by ring] at e
    linarith
  have k := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) n)
  rw [exact_energy,show (n:ℝ)/(center w)^2 = n*(1/(center w)^2) by ring]
  constructor <;> linarith only [v,k,show (0:ℝ) ≤ 1/n by positivity,
    show (0:ℝ) ≤ n*(1/(center w)^2) by positivity]

private lemma budget {r n K : ℝ} (hr : 500 ≤ r) (hn : 0 < n)
    (lo : r ≤ K*n) (hi : n ≤ K*r) (u : K ≤ 5) :
    weight r n * (n * (1/r^5) + 1/n^3) ≤ K^2/2 + 1/2 := by
  have hp : 0 < r := by linarith
  have l : (r/n)^2 ≤ K^2 := by gcongr; exact (div_le_iff₀ hn).mpr lo
  have b : (n/r)^2 ≤ K^2 := by gcongr; exact (div_le_iff₀ hp).mpr hi
  have k : 0 < K := pos_of_mul_pos_left (hn.trans_le hi) hp.le
  have t : (n/r)^2 / r ≤ 1 := by
    rw [div_le_iff₀ hp]
    nlinarith
  calc
    _ = (r/n)^2 / 2 + ((n/r)^2 / r) / 2 := by unfold weight; field_simp;ring
    _ ≤ _ := by linarith only [t,l]

theorem quadratic (h : 500 ≤ center w) (p : 0 < n) {K : ℝ}
    (lo : center w ≤ K*n) (hi : (n:ℝ) ≤ K*center w) (u : K ≤ 5) (J : ℝ) :
    |weight (center w) n * (U w J n - profile J (center w)) -
      ((n:ℝ)-center w)^2| ≤ K^2/2 + 1/2 := by
  have hp : 0 < center w := by linarith
  have pn : (0:ℝ) < n := by positivity
  have P := weight_pos hp p
  have eq : weight (center w) n * (U w J n - profile J (center w)) -
      ((n:ℝ)-center w)^2 = weight (center w) n *
        (n * (line w - 2/(center w)^2) + (R n - 2/(n:ℝ))) := by
    rw [exact_energy,profile]
    unfold weight
    field_simp
    ring
  rw [eq, abs_mul, abs_of_pos P]
  apply le_trans _ (budget h pn lo hi u)
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) P.le
  rw [abs_mul,abs_of_pos pn]
  exact add_le_add (mul_le_mul_of_nonneg_left (line_error h) pn.le) (TailBarrier.rough p).2

theorem optimum (h : 500 ≤ center w) (J : ℝ) :
    |E w J - profile J (center w)| ≤ 16 / (center w)^3 := by
  have hp : 0 < center w := by linarith
  have a := BondRounding.distance h
  have b := abs_le.mp a
  have v : center w ≤ 2 * first w := by linarith
  have j := quadratic h (RunLength.positive w) v (by linarith) (by norm_num) J
  have e : ((first w:ℝ)-center w)^2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a 2
  have m : |weight (center w) (first w) * (E w J - profile J (center w))| ≤ 4 := by
    unfold E
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp j,e,sq_nonneg ((first w:ℝ)-center w)]
  rw [abs_mul,abs_of_pos (weight_pos hp (RunLength.positive w))] at m
  have c : (center w)^3 ≤ 4 * weight (center w) (first w) := by
    unfold weight
    linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg (center w))]
  rw [le_div_iff₀ (by positivity)]
  linarith only [m,mul_le_mul_of_nonneg_left c (abs_nonneg (E w J - profile J (center w)))]

end Dipolar.LengthProfile
