module

public import Dipolar.HeatWindow
public import Dipolar.HeatReserve

/-!
# From a retained heat kernel to an explicit many-column test
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel
open Dipolar.HeatBalance (time)
open Dipolar.HeatCoefficients (square weight discount)
open Dipolar.TailMoments (width)
open Dipolar.WidePowers (dim)
open scoped Classical
namespace Dipolar.HeatScheme

def W (N : ℕ) (T : ℝ) (r : ℕ) :=
  2 * (∑ k ∈ range N, weight T (k+1) r * (k+1:ℝ)) / N

def cost (T : ℝ) (i j : ℕ) := 4 * (i:ℝ) * j * weight T i j
def gain (T : ℝ) (N : ℕ) :=
  ∑ j ∈ range N, ∑ i ∈ range N, cost T (i+1) (j+1)

variable {h N i j r : ℕ} {T : ℝ}

theorem nonneg (N : ℕ) (T : ℝ) (r : ℕ) : 0 ≤ W N T r :=
  div_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    mul_nonneg (HeatCoefficients.nn ..) (by positivity))) (by positivity)

theorem order (e : i ≤ j) (T : ℝ) (r : ℕ) : weight T (j+1) r ≤ weight T (i+1) r := by
  unfold weight interaction radiusSq
  apply max_le_max le_rfl
  refine sub_le_sub ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  push_cast
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.succ_le_succ e) 2) _) (by norm_num)

theorem cap (p : 0 < N) (T : ℝ) (r : ℕ) :
    W N T r * N ≤ MixedRank.rate N N (fun i => weight T (i+1) r) := by
  rw [W,div_mul_cancel₀ _ (by positivity),MixedRank.rate]
  refine le_of_eq (congrArg (fun x : ℝ => 2 * x) (sum_congr rfl ?_))
  intro k e
  rw [min_eq_left (Nat.succ_le_of_lt (mem_range.mp e)),Nat.cast_succ]

theorem budget (a : 0 ≤ T) (p : 0 < r) (e : r ≤ N) : W N T r ≤ 2 * HeatReserve.value r := by
  have d : (0:ℝ) < r := by exact_mod_cast p
  have v : (r:ℝ) ≤ N := by exact_mod_cast e
  have u : 0 < (N:ℝ) := d.trans_le v
  have z : ∑ k ∈ range N, weight T (k+1) r * (k+1:ℝ) ≤
      2 * (∑ k ∈ range N, LayerMoment.term r k) := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    refine le_trans (mul_le_mul_of_nonneg_right (HeatCoefficients.upper a _ _)
      (by positivity : 0 ≤ (k+1:ℝ))) ?_
    rw [LayerMoment.term,PlaneKernel.swap]
    exact le_of_eq (by ring)
  have c := z.trans (mul_le_mul_of_nonneg_left (LayerMoment.partial_sum r N) (by norm_num))
  rw [LayerMoment.debit,ite_eq_right (by omega),Int.cast_natCast,
    abs_of_pos d] at c
  rw [W,HeatReserve.value]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c
    (by norm_num : (0:ℝ) ≤ 2)) u.le) ?_
  field_simp
  exact v

theorem scheme (a : 20 ≤ h) (b : 3*N+2 ≤ h) (p : 0 < N) (q : 0 ≤ T) :
    MixedMany.Scheme h N (square T N) (W N T) := by
  refine ⟨by change N < h;omega,⟨le_rfl,HeatCoefficients.nn T⟩,fun _ _ => nonneg ..,
    fun _ _ _ _ e _ => order e _ _,fun _ _ => cap p _ _,?_⟩
  intro j e
  have t := HeatReserve.budget a b (mem_range.mp e)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  exact sum_le_sum fun i f => budget q (Nat.succ_pos i) (mem_range.mp (mem_filter.mp f).1)

theorem evaluate (T : ℝ) (p : 0 < N) :
    MixedMany.total N (square T N) (W N T) = gain T N := by
  rw [MixedMany.total,mul_sum,gain]
  refine sum_congr rfl fun j _ => ?_
  rw [W]
  change 2 * (N:ℝ) * ((j+1:ℝ) * (2 * _ / N)) = ∑ i ∈ range N, cost T (i+1) (j+1)
  simp only [mul_sum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [cost,Nat.cast_succ,Nat.cast_succ]
  field_simp
  ring

theorem criterion (a : 60 ≤ h) (b : 6*(N-1) ≤ h+1) (p : 0 < N)
    (g : 8 * LayerPrice.H h - 387/100 ≤ gain (time 5 h) N) :
    ColumnCriterion.Test h := by
  have j := HeatBalance.positive (by norm_num : (0:ℝ)<5) h
  exact LayerNarrow.criterion (by omega) p b (scheme (by omega) (by omega) p j.le)
    (HeatWindow.pays a N) ((evaluate _ p).symm ▸ g)

end Dipolar.HeatScheme
