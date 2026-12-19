module

public import Dipolar.WindowIdentity

/-!
# A minimum valid at every Gaussian scale

The two-site interval minimizes the endpoint correction among all
nonempty intervals, before integration in the Gaussian parameter.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
open Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.SpectralGap (sign sign_eq sign_neg sign_zero sign_norm)
open Dipolar.PlaneEnergy (sign_add sign_square)
open Dipolar.WindowIdentity
namespace Dipolar.WindowMinimum

def excess (q : ℝ) (m : ℕ) := window m (twisted (gaussian q)) - m * theta q π

variable {q : ℝ} {m : ℕ}

theorem decreasing (p : 0 < q) (l : q < 1) (n : ℕ) :
    Antitone (fun k : ℕ => coeff q n k) := by
  apply antitone_nat_of_succ_le
  intro k
  apply (div_le_div_iff_of_pos_right (central p n)).mp
  change normalized q n (↑(k+1:ℕ)) ≤ normalized q n k
  rw [step p l]
  apply mul_le_of_le_one_left (div_nonneg (coeff_nonnegative p n k) (central p n).le)
  have r := factor_lt p l k
  have a := factor_pos p n
  have b := mul_le_of_le_one_right a.le r.le
  rw [div_le_iff₀ (sub_pos.mpr (b.trans_lt (factor_lt p l n))),one_mul]
  linarith only [b,r]

theorem compare (p : 0 < q) (l : q < 1) (n : ℕ) (e : 0 < m) :
    sign m * coeff q n m ≤ coeff q n 2 := by
  by_cases w : m = 1
  · rw [w,Nat.cast_one,SpectralGap.sign_one,neg_one_mul]
    exact (neg_nonpos.mpr (coeff_nonnegative p _ _)).trans (coeff_nonnegative p _ _)
  have r : sign m ≤ 1 := by simpa only [sign_norm] using Real.le_norm_self (sign m)
  exact (mul_le_of_le_one_left (coeff_nonnegative p n m) r).trans
    (decreasing p l n (show 2 ≤ m by omega))

theorem finite (p : 0 < q) (l : q < 1) (e : 0 < m) (n : ℕ) :
    0 ≤ correction q n 2 ∧ correction q n 2 ≤ correction q n m := by
  induction n with
  | zero => simp [WindowIdentity.zero]
  | succ n ih =>
    rw [recurrence p l n 2,recurrence p l n m]
    have e₂ : sign ↑(2:ℕ) = 1 := by
      rw [show ((2:ℕ):ℤ) = 1+1 by norm_num,sign_add,SpectralGap.sign_one]
      norm_num
    rw [e₂,one_mul]
    have r : coeff q n 2 ≤ coeff q n 0 := decreasing p l n (by decide : 0 ≤ 2)
    have v : 0 ≤ 2 * factor q n := mul_nonneg (by norm_num) (factor_pos p _).le
    exact ⟨add_nonneg (mul_nonneg (sq_nonneg _) ih.1) (mul_nonneg v (sub_nonneg.mpr r)),
      add_le_add (mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (compare p l n e) _) v)⟩

theorem limit (p : 0 < q) (l : q < 1) (m : ℕ) :
    Tendsto (fun n => correction q n m / coeff q n 0) atTop (𝓝 (excess q m)) := by
  have r : Tendsto (fun n => window m (twisted (normalized q n))) atTop
      (𝓝 (window m (twisted (gaussian q)))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact (coefficient_limit p l ((i:ℤ)-j)).const_mul _
  have t := r.sub ((converges p l π).const_mul (m:ℝ))
  simpa only [correction,excess,window,twisted,stage,normalized,sub_div,
    sum_div,mul_div_assoc] using t

theorem minimum (p : 0 < q) (l : q < 1) (e : 0 < m) :
    0 ≤ excess q 2 ∧ excess q 2 ≤ excess q m := by
  exact ⟨ge_of_tendsto (limit p l 2) (Eventually.of_forall fun n =>
    div_nonneg (finite p l e n).1 (central p n).le),
    le_of_tendsto_of_tendsto (limit p l 2) (limit p l m)
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right (finite p l e n).2
        (central p n).le)⟩

end Dipolar.WindowMinimum
