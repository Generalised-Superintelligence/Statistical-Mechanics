module

public import Dipolar.FiniteFilter

/-!
# Summability of the two filtered kernels

The first channel has an absolutely summable kernel and absolutely
summable first differences with a distance weight. The remainder has
a finite third moment. This allows two discrete integrations by parts
and still leaves a finite first moment.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.LatticeDecay Dipolar.FiniteFilter

namespace Dipolar.MaskDecay

variable {w : Site → ℝ} {g : Site → Kernel}

theorem iterated (p : ∀ z, Summable (fun a => w a * g a z))
    (S : Finset Site) (n : ℕ) (z : Site) :
    Summable (fun a => w a * iterate S (g a) n z) := by
  induction n generalizing z with
  | zero => exact p z
  | succ n h =>
    simp only [iterate,reject,average,mul_sub,← mul_div_assoc,Finset.mul_sum]
    exact (h z).sub ((summable_sum (fun i _ => h (z + (i.1-i.2)))).div_const _)

theorem series_sum (p : ∀ z, Summable (fun a => w a * g a z))
    (S : Finset Site) (n : ℕ) (z : Site) :
    Summable (fun a => w a * series S (g a) n z) := by
  induction n with
  | zero => simp [series]
  | succ n h =>
    simp only [series,mul_add]
    exact h.add (iterated p S n z)

theorem weighted {d : ℕ} {f : Kernel} (p : Fast d f) :
    Summable fun a => scale a ^ d * f a := by
  apply Summable.of_norm_bounded p
  intro a
  have s := positive a
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos s _)]

theorem cubic {S : Finset Site} (u : S.Nonempty) : Fast 3 (rest S) := by
  let g := fun (a z : Site) => interaction (a+z) - model a z
  have h (z : Site) : Summable fun a => scale a ^ 3 * g a z := weighted (third z)
  have e (a : Site) : iterate S (g a) 5 0 = rest S a := by
    unfold g
    rw [FiniteFilter.sub,shift,add_zero,cancel u (DifferenceDegree.taylor a),sub_zero]
    rfl
  have d := (iterated (w := fun a => scale a ^ 3) (g := g) h S 5 0).abs
  have q (a : Site) : |scale a ^ 3| = scale a ^ 3 := abs_of_pos (pow_pos (positive a) 3)
  simpa only [Fast,e,abs_mul,q] using d

theorem translate (z : Site) : Summable fun a => interaction (a+z) :=
  (Equiv.addRight z).summable_iff.mpr PlaneKernel.summable

theorem shift_series (S : Finset Site) (n : ℕ) (f : Kernel) (x y : Site) :
    series S (fun z => f (x+z)) n y = series S f n (x+y) := by
  induction n with
  | zero => rfl
  | succ n h => simp only [series,h,shift]

theorem effective_sum (S : Finset Site) : Summable (effective S) := by
  have h := series_sum (w := fun _ => 1) (g := fun a z => interaction (a+z))
    (fun z => by simpa only [one_mul] using translate z) S 5 0
  change Summable (fun a => series S interaction 5 a)
  simpa only [shift_series,one_mul,add_zero] using h

theorem sub_series (S : Finset Site) (f h : Kernel) (n : ℕ) (x : Site) :
    series S (fun a => f a - h a) n x = series S f n x - series S h n x := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    simp only [series,ih,FiniteFilter.sub]
    ring

theorem shifted_increment (z u : Site) :
    Summable fun a => scale a * (interaction (a+z+u) - interaction (a+z)) := by
  have h (z : Site) := weighted (increment z)
  simpa only [pow_one,mul_sub,sub_sub_sub_cancel_right,add_assoc] using
    (h (z+u)).sub (h z)

theorem gradient (S : Finset Site) (u : Site) :
    Fast 1 (fun a => effective S (a+u) - effective S a) := by
  let g := fun (a z : Site) => interaction (a+z+u) - interaction (a+z)
  have h := (series_sum (w := scale) (g := g) (fun z => shifted_increment z u) S 5 0).abs
  have e (a : Site) : series S (g a) 5 0 = effective S (a+u) - effective S a := by
    have r : g a = fun z => interaction ((a+u)+z) - interaction (a+z) := by
      ext z; unfold g; rw [add_right_comm a]
    rw [r,sub_series,shift_series,shift_series,add_zero,add_zero]
    rfl
  have q (a : Site) : |scale a| = scale a := abs_of_pos (positive a)
  simpa only [Fast,e,abs_mul,q,pow_one] using h

end Dipolar.MaskDecay
