module

public import Thermal.Crossing
public import Thermal.Cooling

/-!
# Uniqueness and regularity of a physical transition

Supporting lines order the exchange signals even for two different
Gibbs laws. At a fixed temperature they rule out two well separated
pairs of phases of the same widths at different exchange strengths.
The smoothness argument uses independent estimates on cutoff roots
and their derivatives.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open Thermal.Specification Thermal.Grid Thermal.Pure Thermal.WeakLimit
open Thermal.ExchangeBox Thermal.SquareSignal Thermal.Periodic Thermal.StripeSignal
open Thermal.Crossing Thermal.Cooling Thermal.RootLimit
namespace Thermal.Curve

variable {β J K ε δ s J₀ C a B : ℝ} {h : ℕ} {t : Bool} (hs : ((2:ℕ):ℝ) < s)

theorem no_second_crossing (temp : 0 < β) (pos : 0 < h)
    (small : 8 * (ε + δ) < separation h) (atJ : Transition hs β J h t ε δ)
    (atK : Transition hs β K h t ε δ) : K ≤ J := by
  by_contra! lt
  obtain ⟨_,ν,_,high,_⟩ := atJ.1
  obtain ⟨μ,_,low,_,_⟩ := atK.1
  have p := supports hs temp high.pure.1 high.pin (by positivity)
    (repeats_stripe (Nat.succ_pos h) t) K
  have q := supports hs temp low.pure.1 low.pin (by positivity) (repeats_stripe pos t) J
  rw [abs_of_pos (sub_pos.mpr lt),signal_mean (Nat.succ_pos h)] at p
  rw [abs_of_neg (sub_neg.mpr lt),signal_mean pos] at q
  have eq : value (h+1) t - value h t = separation h := gap pos t
  rw [← eq] at small
  have gain := mul_pos (mul_pos temp (sub_pos.mpr lt)) (sub_pos.mpr small)
  linarith only [p,q,gain]

theorem unique (temp : 0 < β) (pos : 0 < h) (small : 8 * (ε + δ) < separation h)
    (atJ : Transition hs β J h t ε δ) (atK : Transition hs β K h t ε δ) : J = K :=
  le_antisymm (no_second_crossing hs temp pos small atK atJ)
    (no_second_crossing hs temp pos small atJ atK)

variable {z v : ℕ → ℝ → ℝ}

def exchange (J₀ : ℝ) (h : ℕ) (z : ℕ → ℝ → ℝ) := curve J₀ (separation h) (total z)

/-- Uniform estimates in inverse temperature suffice to reach T = 0. -/
theorem regularity (J₀ : ℝ) (h : ℕ) (pc : 0 ≤ C) (pa : 0 < a) (pb : 1 ≤ B)
    (hz : Increments z C a B) (hv : Increments v C a B)
    (derivative : ∀ n β, β ∈ Ioi B → HasDerivAt (z n) (v n β) β)
    (cont : ∀ n, ContinuousOn (v n) (Ioi B)) :
    exchange J₀ h z 0 = J₀ ∧
    HasDerivWithinAt (exchange J₀ h z) 0 (Ico 0 B⁻¹) 0 ∧
    ContDiffOn ℝ 1 (exchange J₀ h z) (Ico 0 B⁻¹) := by
  have smooth := smooth_limit pc pa pb hz hv derivative cont
  have left := decay (half_pos pa) (fun _ hb => total_bound pc pa pb hz hb)
  have right := decay (half_pos pa) (fun _ hb => total_bound pc pa pb hv hb)
  exact ⟨at_zero _ _ _,derivative_zero _ _ left.1 _,
    regular _ _ (zero_lt_one.trans_le pb) left.1 right.2 smooth.1 smooth.2⟩

theorem location (J₀ : ℝ) (pos : 0 < h) (pc : 0 ≤ C) (pa : 0 < a) (pb : 1 ≤ B)
    (hz : Increments z C a B) {T : ℝ} (ht : T ∈ Ioo 0 B⁻¹) :
    |exchange J₀ h z T - J₀| ≤
      T * (size C a * Real.exp (-(a / 2 * T⁻¹))) / separation h := by
  have b := (lt_inv_comm₀ ht.1 (zero_lt_one.trans_le pb)).mp ht.2
  have sep := (separation_bounds pos).1
  rw [exchange,curve,add_sub_cancel_left,abs_div,abs_mul,abs_of_pos sep,abs_of_pos ht.1]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (total_bound pc pa pb hz b) ht.1.le) sep.le

theorem physical (pos : 0 < h) (pc : 0 ≤ C) (pa : 0 < a) (pb : 1 ≤ B)
    (hz : Increments z C a B) {T : ℝ} (ht : T ∈ Ioo 0 B⁻¹)
    (small : 8 * (ε + δ) < separation h)
    (low : Ensemble hs T⁻¹ (fun n => shift T⁻¹ J₀ h (z n T⁻¹)) (stripe h t) ε)
    (high : Ensemble hs T⁻¹ (fun n => shift T⁻¹ J₀ h (z n T⁻¹)) (stripe (h+1) t) δ) :
    Transition hs T⁻¹ (exchange J₀ h z T) h t ε δ := by
  have b := (lt_inv_comm₀ ht.1 (zero_lt_one.trans_le pb)).mp ht.2
  have limit := (uniform_limit pc pa pb hz).tendsto_at b
  have e : exchange J₀ h z T = shift T⁻¹ J₀ h (total z T⁻¹) := by
    unfold exchange curve shift
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [e]
  exact transition_of_estimates hs (inv_pos.mpr ht.1) pos small
    (tendsto_const_nhds.add (limit.div_const _)) low high

end Thermal.Curve
