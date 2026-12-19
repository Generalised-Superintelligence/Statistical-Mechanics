module

public import Lattice.FlowLogisticCore
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# An exponentially accurate occupation on the central energy interval
-/

@[expose] public section
noncomputable section
open Set Filter Topology Real Finset
open Lattice.FlowLogistic (p p_le_one p_nonneg)
namespace Lattice.RationalCenter

/-- The exponential series at half the energy. Squaring its value keeps
the approximating occupation inside the physical interval on the whole line. -/
def series (n : ℕ) (y : ℝ) := ∑ j ∈ range n, y^j / j.factorial
def squash (x : ℝ) := 1/(1+x^2)
def core (n : ℕ) (x : ℝ) := squash (series (6*n) (x/2))

theorem squash_unit (x : ℝ) : squash x ∈ Icc (0:ℝ) 1 := by
  refine ⟨by unfold squash; positivity,?_⟩
  exact div_le_self zero_le_one (by nlinarith [sq_nonneg x])

theorem squash_lipschitz (x y : ℝ) : |squash x-squash y| ≤ |x-y| := by
  have h : |y+x| ≤ (1+x^2)*(1+y^2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (y-1),sq_nonneg (x+1),
      sq_nonneg (y+1),sq_nonneg (x*y)]
  rw [show squash x-squash y = (y-x)*(y+x)/((1+x^2)*(1+y^2)) by
    unfold squash; field_simp;ring,abs_div,abs_of_pos (by positivity : 0<(1+x^2)*(1+y^2)),
    abs_mul,abs_sub_comm y x,div_le_iff₀ (by positivity)]
  gcongr

theorem series_bound (x : ℝ) (n : ℕ) :
    |series n x-exp x| ≤ exp (2*|x|)/2^n := by
  have h : Tendsto (fun m => series m x) atTop (𝓝 (exp x)) := by
    have l := (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
    rw [Real.exp_eq_exp_ℝ]
    exact l
  apply le_of_tendsto ((h.const_sub (series n x)).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  change |series n x-series m x| ≤ _
  rw [abs_sub_comm,series,series,← Finset.sum_Ico_eq_sub _ hm,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (∑ j ∈ Finset.Ico n m, |x^j/(j.factorial:ℝ)|)*2^n :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ ∑ j ∈ Finset.Ico n m, (2*|x|)^j/(j.factorial:ℝ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ _),div_mul_eq_mul_div,mul_pow,
        mul_comm (|x|^j)]
      gcongr
      · norm_num
      · exact (Finset.mem_Ico.mp hj).1
    _ ≤ series m (2*|x|) := by
      unfold series
      exact sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun _ _ _ => by positivity)
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by positivity) _

theorem core_bound {n : ℕ} {x : ℝ} (hx : |x| ≤ 2*n) :
    |core n x-p x| ≤ 1/2^n := by
  have ht : squash (exp (x/2)) = p x := by
    rw [squash,p,pow_two,← exp_add,add_halves]
  rw [core,← ht]
  refine (squash_lipschitz ..).trans ((series_bound ..).trans ?_)
  have h : 2*|x/2| ≤ (n:ℝ)*2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have v : exp 2 ≤ (2:ℝ)^5 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_three,exp_pos 1]
  rw [pow_mul (2:ℝ) 6 n,← one_pow (M:=ℝ) n,← div_pow]
  refine le_trans (div_le_div_of_nonneg_right (exp_le_exp.mpr h) (by positivity)) ?_
  rw [exp_nat_mul,← div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num at v ⊢;linarith) n

#print axioms core_bound

end Lattice.RationalCenter
