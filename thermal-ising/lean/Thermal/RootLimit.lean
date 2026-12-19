module

public import Thermal.Cutoff
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Removing a smooth cutoff

The increments of the root and of its derivative have the same
summable majorant. Telescoping gives uniform convergence on a whole
half-line and an exponential bound for each limit.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open Thermal.Cutoff
namespace Thermal.RootLimit

def envelope (C a β : ℝ) (n : ℕ) := C * Real.exp (-(a * β * Real.sqrt (↑(n+1 : ℕ))))

def size (C a : ℝ) := C * ∑' k : ℕ, Real.exp (-(a / 2 * Real.sqrt k))

def total (z : ℕ → ℝ → ℝ) (β : ℝ) := ∑' n, (z (n+1) β - z n β)

variable {C a B β : ℝ} {z v : ℕ → ℝ → ℝ}

theorem envelope_sum (C : ℝ) (pa : 0 < a) (pb : 0 < β) : Summable (envelope C a β) :=
  ((summable_nat_add_iff 1).mpr (summable_sqrt_exponential (mul_pos pa pb))).mul_left C

theorem envelope_bound (pc : 0 ≤ C) (pa : 0 < a) (pb : 1 ≤ β) :
    (∑' n, envelope C a β n) ≤ size C a * Real.exp (-(a / 2 * β)) := by
  have h := mul_le_mul_of_nonneg_left (sqrt_exponential_tail pa pb 1) pc
  simp only [Nat.cast_one,Real.sqrt_one,mul_one,Nat.add_comm 1] at h
  unfold envelope size
  rw [tsum_mul_left]
  convert h using 1
  rw [show a / 2 * β = a * β / 2 by ring]
  ring

structure Increments (z : ℕ → ℝ → ℝ) (C a B : ℝ) : Prop where
  start : ∀ β ∈ Ioi B, z 0 β = 0
  change : ∀ n β, β ∈ Ioi B → |z (n+1) β - z n β| ≤ envelope C a β n

theorem uniform_limit (pc : 0 ≤ C) (pa : 0 < a) (pb : 1 ≤ B)
    (h : Increments z C a B) : TendstoUniformlyOn z (total z) atTop (Ioi B) := by
  have bound (n : ℕ) (β : ℝ) (hb : β ∈ Ioi B) :
      ‖z (n+1) β - z n β‖ ≤ envelope C a B n := by
    rw [Real.norm_eq_abs]
    refine (h.change n β hb).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))) pc)
    exact mul_le_mul_of_nonneg_left (le_of_lt hb) pa.le
  have u := tendstoUniformlyOn_tsum_nat (f := fun n β => z (n+1) β - z n β)
    (envelope_sum C pa (zero_lt_one.trans_le pb)) bound
  apply u.congr
  exact Eventually.of_forall fun n β hb => by
    dsimp only
    rw [Finset.sum_range_sub (fun k => z k β),h.start β hb,sub_zero]

theorem total_bound (pc : 0 ≤ C) (pa : 0 < a) (pb : 1 ≤ B)
    (h : Increments z C a B) (hb : β ∈ Ioi B) :
    |total z β| ≤ size C a * Real.exp (-(a / 2 * β)) := by
  have b : 1 ≤ β := pb.trans (le_of_lt hb)
  have s := envelope_sum C pa (zero_lt_one.trans_le b)
  have u : Summable (fun n => |z (n+1) β - z n β|) :=
    s.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => h.change n β hb
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using u)).trans ?_
  exact (u.tsum_le_tsum (fun n => h.change n β hb) s).trans (envelope_bound pc pa b)

theorem smooth_limit (pc : 0 ≤ C) (pa : 0 < a) (pb : 1 ≤ B)
    (hz : Increments z C a B) (hv : Increments v C a B)
    (derivative : ∀ n β, β ∈ Ioi B → HasDerivAt (z n) (v n β) β)
    (cont : ∀ n, ContinuousOn (v n) (Ioi B)) :
    (∀ β ∈ Ioi B, HasDerivAt (total z) (total v β) β) ∧ ContinuousOn (total v) (Ioi B) := by
  have u := uniform_limit pc pa pb hv
  exact ⟨fun _ hb => hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi u
      (Eventually.of_forall derivative) (fun _ h => (uniform_limit pc pa pb hz).tendsto_at h) hb,
    u.continuousOn (Eventually.of_forall cont).frequently⟩

end Thermal.RootLimit
