module

public import Thermal.SquareSignal

/-!
# Periodic reference patterns

The cofinal cube sizes can be chosen separately for each reference
pattern. The Gibbs state needs no periodicity. Its sitewise mismatch
probabilities are the only probabilistic input to the supporting bound.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open Thermal.Cuts Thermal.Specification Thermal.Grid Thermal.Pure Thermal.WeakLimit
open Thermal.ExchangeBox Thermal.SquareSignal
namespace Thermal.Periodic

variable {d H : ℕ} {E : Type}

/-- The function is periodic along all coordinate axes, with period H. -/
def Repeats (H : ℕ) (f : Site d → E) : Prop :=
  ∀ i t, f (i + H • t) = f i

theorem repeats_signal {q : State} (h : Repeats H q) : Repeats H (signal q) := by
  intro i t
  unfold signal
  congr 1
  refine sum_congr rfl fun z _ => ?_
  simp only [pair,sign,add_sub_right_comm i (H • t) z,h i t,h (i-z) t]

theorem tile_site {n : ℕ} (t : Box d n) (i : Box d H) :
    loc (tile n H (t,i)) = loc i + H • loc t := by
  funext j
  simp [loc,tile,finProdFinEquiv_apply_val,nsmul_eq_mul]

theorem period_average {f : Site d → ℝ} (h : Repeats H f) {n : ℕ} (hn : 0 < n) :
    average f (n*H) = average f H := by
  unfold average
  rw [sum_tile]
  simp_rw [tile_site,h _ _]
  rw [sum_const,card_univ,nsmul_eq_mul,count,count,count,Nat.cast_mul,mul_pow]
  exact mul_div_mul_left _ _ (by positivity)

theorem period_limit {f : Site d → ℝ} (h : Repeats H f) :
    Tendsto (fun n => average f (n*H)) atTop (𝓝 (average f H)) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ hn => (period_average h hn).symm)

theorem average_affine (f : Site d → ℝ) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    average (fun i => a * f i - b) n = a * average f n - b := by
  unfold average
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,sub_div,
    mul_div_assoc,mul_div_cancel_left₀ _ (by rw [count]; positivity)]

/-- The dimensionless pressure as a function of exchange. -/
def pressure (s β J : ℝ) := β * pressureLimit 2 s J β 0

theorem supports {β s ε : ℝ} (hs : ((2:ℕ):ℝ) < s) (temp : 0 < β) {J : ℝ}
    {μ : Law Plane} (gibbs : IsGibbs (inversePower hs J) β μ)
    {q : State} (pin : ∀ i, errorAt q i μ ≤ ε) (pos : 0 < H) (pattern : Repeats H q)
    (J' : ℝ) :
    pressure s β J + β * ((J'-J) * average (signal q) H - |J'-J| * (8 * ε)) ≤
      pressure s β J' := by
  have cofinal : Tendsto (fun n => n * H) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n pos) tendsto_id
  have h := ((period_limit (repeats_signal pattern)).const_mul (J'-J)).sub_const (|J'-J| * (8*ε))
  have ha : Tendsto (fun n => average (fun i => (J'-J) * signal q i - |J'-J| * (8*ε)) (n*H))
      atTop (𝓝 ((J'-J) * average (signal q) H - |J'-J| * (8*ε))) :=
    h.congr' ((eventually_gt_atTop 0).mono fun _ hn =>
      (average_affine _ _ _ (Nat.mul_pos hn pos)).symm)
  have low := thermodynamic_support hs J temp gibbs _ (expected_gain hs J J' pin) cofinal ha
  unfold pressure
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left low temp.le

end Thermal.Periodic
