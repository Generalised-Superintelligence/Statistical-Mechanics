module

public import Lattice.PatternFluctuationCore

/-!
# Finite support penalties at mean and pointwise scales
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Classical BigOperators Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Lattice.Pattern Lattice.PatternMeasure
namespace Lattice.PatternFluctuation

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
variable {L R C M H H' β : ℝ} {B : Finset (d → ℤ)} {q : Finset (d → ℤ) → ℝ}

theorem bounded_penalty (hL : 1≤L) (hR : 1≤R) (hC : 0≤C)
    (radius : ∀ a ∈ B, ‖vec a‖ ≤ R) {a b : d → ℤ} (ha : a∈B) (hb : b∈B) :
    penalty C L (b-a) ≤ 9*C*R^2/L^(1/4:ℝ) := by
  unfold penalty
  refine div_le_div_of_nonneg_right ?_ (rpow_nonneg (zero_le_one.trans hL) _)
  have h : 1+‖vec (b-a)‖ ≤ 3*R := by linarith [norm_difference radius ha hb]
  calc
    _ ≤ C*(3*R)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hC
    _ = _ := by ring

theorem mean_smoothing_bound (op : IsOpen D) (bd : Bornology.IsBounded D)
    (hq : q ∅=0) (hM : 0≤M) (cap : ∀ T, T⊆B → |q T|≤M)
    (hL : 1≤L) (hR : 1≤R) (hC : 0≤C) (radius : ∀ a ∈ B, ‖vec a‖ ≤ R)
    (control : billControl bd (PatternBill.poolBox d L) C L) :
    (∫ θ in unitCell, smoothingError q B (PatternBill.poolBox d L) id L (sites bd L θ)) ≤
      18*C*M*((B.card:ℝ)+1)^2*R^2/L^(1/4:ℝ) := by
  have h := mean_smoothing (h:=id) op bd hq hM cap (PatternBill.pool_nonempty L)
    (zero_lt_one.trans_le hL) control
  have hp := double_sum_bound B (fun a b => penalty C L (b-a))
    (show 0≤9*C*R^2/L^(1/4:ℝ) by positivity) (fun a ha b hb => bounded_penalty hL hR hC radius ha hb)
  refine h.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_)
  ring

theorem global_short_bound (hL : 1≤L) (hH : 0≤H) (hH' : 0≤H')
    (A : Finset (d → ℤ)) (y : d → ℤ)
    (long : ∀ z, |crossingDefect (L • D) A (areaInv d L) z| ≤ H)
    (short : ∀ z, ‖vec z‖ ≤ L^β → |crossingDefect (L • D) A (areaInv d L) z| ≤ H'/L^β) :
    crossingDefect (L • D) A (areaInv d L) y ≤ (H'+H*‖vec y‖)/L^β := by
  have hp : 0 < L^β := rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  apply (le_abs_self _).trans
  by_cases hy : ‖vec y‖ ≤ L^β
  · exact (short y hy).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le)
  · refine (long y).trans ((le_div_iff₀ hp).mpr ?_)
    have h := mul_le_mul_of_nonneg_left (le_of_not_ge hy) hH
    linarith

theorem pointwise_smoothing_bound (bd : Bornology.IsBounded D)
    (hq : q ∅=0) (hM : 0≤M) (cap : ∀ T, T⊆B → |q T|≤M)
    (hL : 1≤L) (hR : 1≤R) (hC : 0≤C) (hH : 0≤H) (hH' : 0≤H') (hb : β≤1/4)
    (radius : ∀ a ∈ B, ‖vec a‖ ≤ R)
    (control : billControl bd (PatternBill.poolBox d L) C L) (θ : d → ℝ) (hθ : θ∈unitCell)
    (long : ∀ z, |crossingDefect (L • D) (sites bd L θ) (areaInv d L) z| ≤ H)
    (short : ∀ z, ‖vec z‖ ≤ L^β → |crossingDefect (L • D) (sites bd L θ) (areaInv d L) z| ≤ H'/L^β) :
    smoothingError q B (PatternBill.poolBox d L) id L (sites bd L θ) ≤
      (4*H'+8*H+18*C)*M*((B.card:ℝ)+1)^2*R^2/L^β := by
  have hp : 0<L^β := rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hR2 : 1≤R^2 := by nlinarith
  have hRs : R≤R^2 := by nlinarith
  have hshort (a b : d → ℤ) (ha : a∈B) (hbb : b∈B) :
      2*crossingDefect (L • D) (sites bd L θ) (areaInv d L) (b-a)+penalty C L (b-a) ≤
        (2*H'+4*H+9*C)*R^2/L^β := by
    have h := global_short_bound hL hH hH' (sites bd L θ) (b-a) long short
    have hN := norm_difference radius ha hbb
    have hn : H'+H*‖vec (b-a)‖ ≤ (H'+2*H)*R^2 := by
      have he := mul_le_mul_of_nonneg_left hN hH
      have h1 := le_mul_of_one_le_right hH' hR2
      have h2 := mul_le_mul_of_nonneg_left hRs (show 0≤2*H by positivity)
      nlinarith only [he,h1,h2]
    have hb' : penalty C L (b-a) ≤ 9*C*R^2/L^β :=
      (bounded_penalty hL hR hC radius ha hbb).trans (div_le_div_of_nonneg_left
        (by positivity) hp (rpow_le_rpow_of_exponent_le hL hb))
    calc
      _ ≤ 2*((H'+H*‖vec (b-a)‖)/L^β) + 9*C*R^2/L^β :=
        add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) hb'
      _ ≤ 2*((H'+2*H)*R^2/L^β)+9*C*R^2/L^β := add_le_add
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn hp.le) (by norm_num)) le_rfl
      _ = _ := by ring
  have hs := smoothing_pointwise (h:=id) hq hM cap (PatternBill.pool_nonempty L)
    (zero_lt_one.trans_le hL) control θ hθ
  have hsum := double_sum_bound B (fun a b =>
    2*crossingDefect (L • D) (sites bd L θ) (areaInv d L) (b-a)+penalty C L (b-a))
    (show 0≤(2*H'+4*H+9*C)*R^2/L^β by positivity) (fun a ha b hb => hshort a b ha hb)
  refine hs.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  ring

end Lattice.PatternFluctuation
