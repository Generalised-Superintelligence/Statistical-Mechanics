module

public import Dipolar.PowerDecay
public import Dipolar.FilterSwap

/-!
# Spatial filtering of the interaction at a general exponent
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.LatticeDecay
open Dipolar.FiniteFilter Dipolar.FiniteChange Dipolar.MaskDecay Dipolar.FilterSwap
open Dipolar.OpenHamiltonian (exchange bonds)
namespace Dipolar.PowerMask

variable (P : Exponent) {S : Finset Site}

theorem cubic {S : Finset Site} (u : S.Nonempty) : Fast 3 (P.rest S) := by
  let g := fun (a z : Site) => P.interaction (a+z) - PowerDecay.model P a z
  have h (z : Site) : Summable fun a => scale a ^ 3 * g a z := MaskDecay.weighted (PowerDecay.third P z)
  have e (a : Site) : iterate S (g a) 5 0 = P.rest S a := by
    unfold g
    rw [FiniteFilter.sub,FiniteFilter.shift,add_zero,cancel u (PowerDecay.degree P a),sub_zero]
    rfl
  have d := (iterated (w := fun a => scale a ^ 3) (g := g) h S 5 0).abs
  have q (a : Site) : |scale a ^ 3| = scale a ^ 3 := abs_of_pos (pow_pos (positive a) 3)
  simpa only [Fast,e,abs_mul,q] using d

theorem translate (z : Site) : Summable fun a => P.interaction (a+z) :=
  (Equiv.addRight z).summable_iff.mpr P.summable

theorem effective_sum (S : Finset Site) : Summable (P.effective S) := by
  have h := series_sum (w := fun _ => 1) (g := fun a z => P.interaction (a+z))
    (fun z => by simpa only [one_mul] using translate P z) S 5 0
  change Summable (fun a => series S P.interaction 5 a)
  simpa only [shift_series,one_mul,add_zero] using h

theorem shifted_increment (z u : Site) :
    Summable fun a => scale a * (P.interaction (a+z+u) - P.interaction (a+z)) := by
  have h (z : Site) := MaskDecay.weighted (PowerDecay.increment P z)
  simpa only [pow_one,mul_sub,sub_sub_sub_cancel_right,add_assoc] using
    (h (z+u)).sub (h z)

theorem gradient (S : Finset Site) (u : Site) :
    Fast 1 (fun a => P.effective S (a+u) - P.effective S a) := by
  let g := fun (a z : Site) => P.interaction (a+z+u) - P.interaction (a+z)
  have h := (series_sum (w := scale) (g := g) (fun z => shifted_increment P z u) S 5 0).abs
  have e (a : Site) : series S (g a) 5 0 = P.effective S (a+u) - P.effective S a := by
    have r : g a = fun z => P.interaction ((a+u)+z) - P.interaction (a+z) := by
      ext z; unfold g; rw [add_right_comm a]
    rw [r,sub_series,shift_series,shift_series,add_zero,add_zero]
    rfl
  have q (a : Site) : |scale a| = scale a := abs_of_pos (positive a)
  simpa only [Fast,e,abs_mul,q,pow_one] using h

theorem rest_sum (u : S.Nonempty) : Summable (P.rest S) := by
  refine (cubic P u).of_norm_bounded ?_
  intro a
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (one a))

theorem identity (u : S.Nonempty) (F : Finset Site) (x y : Config) (J : ℝ) :
    2 * P.difference J F x y =
      (∑' a, P.effective S a * average S (loss F x y) a) +
      (∑' a, P.rest S a * loss F x y a) - localExchange J (loss F x y) := by
  have a := swap S F x y (effective_sum P S)
  have b : Summable fun a => P.rest S a * loss F x y a := by
    simpa only [add_zero] using FilterSwap.weighted (rest_sum P u) F x y 0
  have e : HasSum (fun a => exchange J a * loss F x y a) (localExchange J (loss F x y)) := by
    have r : localExchange J (loss F x y) = ∑ a ∈ bonds, exchange J a * loss F x y a :=
      sum_congr rfl (fun i h => by rw [exchange,ite_eq_left h])
    rw [r]
    exact hasSum_sum_of_ne_finset_zero fun i h => by simp [exchange,h]
  rw [Exponent.difference,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have d (a : Site) : P.coupling J a * loss F x y a =
      average S (P.effective S) a * loss F x y a + P.rest S a * loss F x y a -
        exchange J a * loss F x y a := by
    rw [Exponent.coupling,P.decomposition S a,sub_mul,add_mul]
  simp_rw [d]
  exact ((a.add b.hasSum).sub e).tsum_eq

end Dipolar.PowerMask
