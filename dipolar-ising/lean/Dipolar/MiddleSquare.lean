module

public import Dipolar.MiddleRates
public import Dipolar.HeatScheme

/-!
# Admissible mixed differences from the exact retained mass
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Set (Ioi)
open Dipolar.PlaneKernel (interaction radiusSq density)
open Dipolar.HeatCoefficients (radial exactWeight)
open Finset
open Dipolar.HeatSquare (block term portion row minorant)
open Dipolar.HeatRetained (kept)
open Dipolar.MixedBudget (Weights)
namespace Dipolar.MiddleSquare

def square (T : ℝ) (N : ℕ) : Weights := ⟨N,N,exactWeight T,0⟩

variable {T : ℝ} {i j N r : ℕ}

theorem nn (a : 0 ≤ T) (i j : ℕ) : 0 ≤ exactWeight T i j :=
  mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi
    fun _ e => HeatCoefficients.positive (a.trans_lt e) i j)

theorem upper (a : 0 ≤ T) (p : 0 < i) (j : ℕ) :
    exactWeight T i j ≤ 2 * interaction (i,j) := by
  rw [exactWeight,← HeatCoefficients.total p]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set (HeatCoefficients.finite p j)
    ?_ (Filter.Eventually.of_forall (fun _ h => lt_of_le_of_lt a h))) (by norm_num)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t e
  exact HeatCoefficients.positive e i j

theorem antitone (a : 0 ≤ T) (e : i ≤ j) (r : ℕ) :
    exactWeight T (j+1) r ≤ exactWeight T (i+1) r := by
  unfold exactWeight
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((HeatCoefficients.finite (Nat.succ_pos j) r).mono_set (Set.Ioi_subset_Ioi a))
    ((HeatCoefficients.finite (Nat.succ_pos i) r).mono_set (Set.Ioi_subset_Ioi a))
    measurableSet_Ioi ?_) (by norm_num)
  intro t h
  have v := a.trans_lt (show T<t from h)
  apply mul_le_mul_of_nonneg_left _ (PlaneKernel.density_nn v)
  refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ v.le))
  simp only [radiusSq,Int.cast_natCast]
  exact add_le_add_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ e) _) _

theorem compare (a : 0 < T) (x y : ℝ) (N : ℕ) :
    MixedBudget.symbol (square T N) x y ≤ kept T x y := by
  apply le_trans _ (setIntegral_mono_on (HeatSquare.finite a.le x y N)
    ((HeatRetained.finite x y).mono_set (Set.Ioi_subset_Ioi a.le)) measurableSet_Ioi
    (fun t e => minorant (a.trans e) x y N))
  simp only [MixedBudget.symbol,MixedBudget.total,square,zero_mul,zero_add,block]
  rw [integral_finsetSum _ (fun j _ => row a.le x y j N)]
  refine sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => portion a.le x y j i)]
  refine sum_le_sum fun i _ => ?_
  unfold term
  rw [integral_mul_const,integral_const_mul]
  exact le_rfl

end Dipolar.MiddleSquare
