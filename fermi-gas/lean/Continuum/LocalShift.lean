module

public import Continuum.ShiftBudget

/-!
# Spectral shift on every set of finite length
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
namespace Continuum.LocalShift

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {ι κ : Type*} {u : ι → H} {v : κ → H} {J : Set ℝ} {r q : ℝ}

def cost (u : ι → H) (q : ℝ) := ∑' i, mass u i ^ q

theorem capped {x : ℝ} (p : 0 ≤ x) (h : 0 < r) (a : 0 < q) (b : q ≤ 1) :
    min r x ≤ r^(1-q) * x^q := by
  rcases le_or_gt r x with v|v
  · rw [min_eq_left v]
    calc
      r = r^(1-q) * r^q := by rw [← Real.rpow_add h,sub_add_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.le v a.le) (by positivity)
  rw [min_eq_right v.le]
  rcases p.eq_or_lt with e|e
  · rw [← e,Real.zero_rpow a.ne',mul_zero]
  calc
    x = x^(1-q) * x^q := by rw [← Real.rpow_add e,sub_add_cancel,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow p v.le (sub_nonneg.mpr b))
      (by positivity)

theorem one_side (s : Spectrum A) (t : Spectrum B) (p : Summable (mass u))
    (m : ∀ x, quad A x - quad B x ≤ quad (GramSeries.op u) x)
    (hJ : volume J ≠ ⊤) (z : volume.real J ≤ r) (h : 0 < r) (a : 0 < q) (b : q ≤ 1)
    (d : Summable (fun i => mass u i ^ q)) :
    (∫ y in J, max (count s.level y - count t.level y) 0) ≤ r^(1-q) * cost u q := by
  refine (ShiftBudget.truncate s t p m (above p h) hJ).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg _)) le_rfl) ?_
  rw [ShiftBudget.cap,cost,← tsum_mul_left]
  have l (i : ι) := capped (show 0 ≤ mass u i from sq_nonneg _) h a b
  have w := d.mul_left (r^(1-q))
  exact (w.of_nonneg_of_le (fun _ => le_min h.le (sq_nonneg _)) l).tsum_le_tsum l w

theorem bound (s : Spectrum A) (t : Spectrum B)
    (p : Summable (mass u)) (w : Summable (mass v))
    (m : ∀ x, quad A x - quad B x ≤ quad (GramSeries.op u) x)
    (n : ∀ x, quad B x - quad A x ≤ quad (GramSeries.op v) x)
    (hJ : volume J ≠ ⊤) (z : volume.real J ≤ r) (h : 0 < r) (a : 0 < q) (b : q ≤ 1)
    (d : Summable (fun i => mass u i ^ q)) (e : Summable (fun i => mass v i ^ q)) :
    (∫ y in J, |count s.level y - count t.level y|) ≤ r^(1-q) * (cost u q + cost v q) := by
  have k := LevelCount.integrable s.finite s.positive
  have j := LevelCount.integrable t.finite t.positive
  have l : IntegrableOn (fun y => max (count s.level y - count t.level y) 0) J :=
    (k.sub j).pos_part.integrableOn
  have f : IntegrableOn (fun y => max (count t.level y - count s.level y) 0) J :=
    (j.sub k).pos_part.integrableOn
  have g (x y : ℝ) : |x-y| = max (x-y) 0 + max (y-x) 0 := by
    rcases le_total x y with i|i
    · rw [abs_of_nonpos (sub_nonpos.mpr i),max_eq_right (sub_nonpos.mpr i),
        max_eq_left (sub_nonneg.mpr i),zero_add,neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.mpr i),max_eq_right (sub_nonpos.mpr i),
        max_eq_left (sub_nonneg.mpr i),add_zero]
  simp_rw [g]
  rw [integral_add l f,mul_add]
  exact add_le_add (one_side s t p m hJ z h a b d) (one_side t s w n hJ z h a b e)

end Continuum.LocalShift
