module

public import Dipolar.MixedSymbol
public import Dipolar.FieldShift

/-!
# The angular error after three Fourier modes

Measuring the remainder in units of 1 + cos x preserves the zero at
the staggered carrier. The successive majorants decrease by a factor
of at least five once the fourth term is reached.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Dipolar.GaussianProduct Dipolar.GaussianTheta
open Dipolar.PlaneKernel
namespace Dipolar.ThetaRemainder

theorem symmetric {f : ℤ → ℝ} (s : Summable f) (e : ∀ n : ℤ, f (-n) = f n) :
    ∑' n : ℤ, f n = f 0 + 2*∑' n : ℕ, f ((n:ℤ)+1) := by
  have a : Summable fun n : ℕ => f n := s.comp_injective Int.ofNat_injective
  have b : Summable fun n : ℕ => f ((n:ℤ)+1) :=
    s.comp_injective (i := fun n : ℕ => (n:ℤ)+1) (fun i j h => by dsimp only at h; omega)
  have u := s.hasSum.nat_add_neg_add_one.tsum_eq
  simp only [e] at u
  rw [← u,a.tsum_add b,a.tsum_eq_zero_add]
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one]
  ring

def term (q x : ℝ) (n : ℕ) := q^(n^2) * (cos (n*x) - cos (n*π))
def price (q : ℝ) (n : ℕ) := q^(n^2)*(n:ℝ)^2

variable {q : ℝ}

theorem step (h : 0 ≤ q) (b : q ≤ 11/16) {n : ℕ} (v : 4 ≤ n) :
    price q (n+1) ≤ price q n * (1/5) := by
  have p : q^(2*n+1) ≤ (11/16:ℝ)^9 :=
    (pow_le_pow_left₀ h b _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have l : (n:ℝ)+1 ≤ 5/4*n := by linarith only [show (4:ℝ) ≤ n by exact_mod_cast v]
  rw [price,price,show (n+1)^2 = n^2+(2*n+1) by ring,pow_add,Nat.cast_add,Nat.cast_one,
    mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul p (pow_le_pow_left₀ (by positivity) l 2) (by positivity) (by positivity)).trans ?_
  linarith only [sq_nonneg (n:ℝ)]

theorem geometric (h : 0 ≤ q) (b : q ≤ 11/16) (n : ℕ) :
    price q (n+4) ≤ (16*q^16)*(1/5)^n := by
  induction n with
  | zero => norm_num [price]; exact le_of_eq (by ring)
  | succ n ih =>
    rw [show n+1+4=n+4+1 by omega,pow_succ _ n,← mul_assoc (16*q^16)]
    exact (step h b (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem local_bound (h : 0 ≤ q) (x : ℝ) (n : ℕ) :
    |term q x n| ≤ price q n * (1+cos x) := by
  have v := FieldShift.difference n x π
  rw [cos_pi,sub_neg_eq_add,abs_of_nonneg (by linarith only [neg_one_le_cos x] :
    0 ≤ cos x + 1),add_comm (cos x)] at v
  rw [term,abs_mul,abs_of_nonneg (pow_nonneg h _),price,mul_assoc]
  exact mul_le_mul_of_nonneg_left v (by positivity)

theorem bound (h : 0 ≤ q) (b : q ≤ 11/16) (x : ℝ) :
    |∑' n : ℕ, term q x (n+4)| ≤ 20*q^16*(1+cos x) := by
  let u := 16*q^16*(1+cos x)
  have a : 0 ≤ 1 + cos x := by linarith only [neg_one_le_cos x]
  have p := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/5) (by norm_num)).mul_left u
  have m (n : ℕ) : ‖term q x (n+4)‖ ≤ u * (1/5)^n := by
    rw [Real.norm_eq_abs]
    exact (local_bound h _ _).trans ((mul_le_mul_of_nonneg_right
      (geometric h b n) a).trans_eq (by unfold u; ring))
  rw [← Real.norm_eq_abs]
  have d := Summable.of_norm_bounded p.summable m
  refine (norm_tsum_le_tsum_norm d.norm).trans ((d.norm.tsum_le_tsum m p.summable).trans ?_)
  rw [p.tsum_eq]
  unfold u
  exact le_of_eq (by ring)

theorem series {t : ℝ} (h : 0 < t) (x : ℝ) :
    MixedSymbol.difference t x =
      2*(term (exp (-t)) x 1 + term (exp (-t)) x 2 + term (exp (-t)) x 3 +
        ∑' n : ℕ, term (exp (-t)) x (n+4)) := by
  let q := exp (-t)
  let f := fun k : ℤ => gaussian q k * delta k x
  have s : HasSum f (MixedSymbol.difference t x) := MixedSymbol.diff_series h x
  have v (k : ℤ) : f (-k) = f k := by simp [f,gaussian,delta]
  have k (n : ℕ) : f ((n:ℤ)+1) = term q x (n+1) := by
    rw [show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by push_cast; rfl]
    simp only [f,gaussian,Int.natAbs_natCast,delta,Int.cast_natCast,term]
  have u : Summable fun n : ℕ => f ((n:ℤ)+1) :=
    s.summable.comp_injective (i := fun n : ℕ => (n:ℤ)+1) (fun i j h => by dsimp only at h; omega)
  rw [← s.tsum_eq,symmetric s.summable v,← u.sum_add_tsum_nat_add 3]
  simp only [k,show f 0 = 0 by simp [f,delta],zero_add,Finset.sum_range_succ,
    Finset.sum_range_zero]
  rfl

end Dipolar.ThetaRemainder
