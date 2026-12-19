module

public import Lattice.RationalTail

/-!
# A bounded rational approximation on an exponentially growing interval
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real Finset
open Lattice.FlowLogistic (p p_le_one p_nonneg)
open Lattice.RationalCenter Lattice.RationalTail
namespace Lattice.RationalGate

def gate (n : ℕ) (x : ℝ) := squash ((x/(2*n))^n)
def approx (n : ℕ) (x : ℝ) := gate n x * core (2*n) x + (1-gate n x) * step n x

variable {n : ℕ} {x : ℝ}

theorem gate_unit (n : ℕ) (x : ℝ) : gate n x ∈ Icc (0:ℝ) 1 := squash_unit _

theorem approx_unit (n : ℕ) (x : ℝ) : approx n x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hg,hu⟩ := gate_unit n x
  have hg' := sub_nonneg.mpr hu
  have h : core (2*n) x ∈ Icc (0:ℝ) 1 := squash_unit _
  have k := step_unit n x
  exact ⟨add_nonneg (mul_nonneg hg h.1) (mul_nonneg hg' k.1),
    (add_le_add (mul_le_of_le_one_right hg h.2)
      (mul_le_of_le_one_right hg' k.2)).trans_eq (by ring)⟩

theorem gate_small (hn : 1 ≤ n) (h : 4*n ≤ |x|) : gate n x ≤ 1/2^n := by
  have b : 0 < (n:ℝ) := by positivity
  have u : 2 ≤ |x/(2*n)| := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*(n:ℝ)),le_div_iff₀ (by positivity)]
    linarith
  have a := pow_le_pow_left₀ (by norm_num) u n
  rw [← abs_pow] at a
  have c := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)
  unfold gate squash
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_abs ((x/(2*n))^n)]

theorem gate_large (hn : 1 ≤ n) (h : |x| ≤ n) : 1-gate n x ≤ 1/2^n := by
  have b : 0 < (n:ℝ) := by positivity
  have u : |x/(2*n)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*(n:ℝ)),div_le_iff₀ (by positivity)]
    linarith
  have a := pow_le_pow_left₀ (abs_nonneg _) u n
  rw [← abs_pow,div_pow (1:ℝ),one_pow] at a
  have c : 1/(2:ℝ)^n ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  let y := (x/(2*n))^n
  calc
    _ = y^2/(1+y^2) := by
      change 1-1/(1+y^2) = _
      field_simp
      ring
    _ ≤ y^2 := div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ _ := by rw [← sq_abs]; nlinarith [abs_nonneg y,show |y| ≤ 1/2^n from a]

theorem crude {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) (x : ℝ) : |s-p x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [h.1,p_le_one x],by linarith [h.2,p_nonneg x]⟩

/-- The error is uniform up to energies of size 2^n. -/
theorem error (hn : 1 ≤ n) (h : |x| ≤ 2^n) : |approx n x-p x| ≤ 2/2^n := by
  obtain ⟨hg,hu⟩ := gate_unit n x
  have hg' := sub_nonneg.mpr hu
  rw [show approx n x-p x = gate n x*(core (2*n) x-p x)+(1-gate n x)*(step n x-p x)
    by unfold approx;ring,show (2:ℝ)/2^n=1/2^n+1/2^n by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hg]
    rcases le_total |x| (4*n) with small|large
    · refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans ((core_bound ?_).trans ?_)
      · push_cast;linarith
      · exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
    · exact (mul_le_of_le_one_right hg (crude (squash_unit _) x)).trans (gate_small hn large)
  · rw [abs_mul,abs_of_nonneg hg']
    rcases le_total |x| n with small|large
    · exact (mul_le_of_le_one_right hg' (crude (step_unit ..) x)).trans (gate_large hn small)
    · exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (step_bound hn large h)

#print axioms approx_unit
#print axioms error

end Lattice.RationalGate
