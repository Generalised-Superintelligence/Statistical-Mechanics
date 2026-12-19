module

public import Dipolar.DefectCore

/-!
# Exact finite core and defect interaction

Cut off a finite set of displacements after filtering. The core is
a fixed finite linear combination of the original pair losses. Every
remaining interaction is a product of two local readings, each zero
away from the defects. The cutoff and the coefficients are independent
of the altered set and of the choice of reference pattern.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.FiniteFilter Dipolar.DefectCore Dipolar.DefectChannels
open Dipolar.LatticeDecay

namespace Dipolar.TailSplit

variable (P : Exponent)

variable {n : ℕ} {S B F D : Finset Site} {x y : Config}

def localPart (J : ℝ) (p : 0 < n) (S B : Finset Site) (f : Kernel) :=
  ((∑ a ∈ B, (P.effective S a * average S f a + P.rest S a * f a)) +
    (∑ b ∈ region n, coefficient P p S B b * f b) - FilterSwap.localExchange J f) / 2

def coupling (p : 0 < n) (S B D : Finset Site) (y : Config) (a : Site) :=
  outside B (P.effective S) a * mass S D y a +
  outside B (P.rest S) a * residual p D y a

def longPart (p : 0 < n) (S B D : Finset Site) (y : Config) :=
  (∑' a, coupling P p S B D y a) / 2

def budget (S : Finset Site) (a : Site) :=
  |P.effective S a| + scale a ^ 2 * |P.rest S a| * 4

theorem positive (S : Finset Site) (a : Site) : 0 ≤ budget P S a := by
  unfold budget
  positivity

theorem summable (u : S.Nonempty) : Summable (budget P S) := by
  have h : Summable fun a => scale a ^ 2 * |P.rest S a| := by
    refine (PowerMask.cubic P u).of_nonneg_of_le (fun a => by positivity) ?_
    intro a
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one a) (by decide)) (abs_nonneg _)
  exact (PowerMask.effective_sum P S).abs.add (h.mul_right 4)

theorem estimate (p : 0 < n) (S B D : Finset Site) (y : Config) (a : Site) :
    |coupling P p S B D y a| ≤ budget P S a * D.card := by
  unfold coupling budget
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,add_mul]
  apply add_le_add
  · exact mul_le_mul (outside_bound ..) (mass_bound ..) (abs_nonneg _) (abs_nonneg _)
  · exact (mul_le_mul (outside_bound ..) (residual_bound ..)
      (abs_nonneg _) (abs_nonneg _)).trans (le_of_eq (by ring))

theorem converges (p : 0 < n) (u : S.Nonempty) (B D : Finset Site) (y : Config) :
    Summable (coupling P p S B D y) :=
  ((summable P u).mul_right (D.card:ℝ)).of_norm_bounded (fun a => by
    rw [Real.norm_eq_abs]
    exact estimate ..)

theorem identity (p : 0 < n) (u : S.Nonempty) (J : ℝ) (B : Finset Site)
    (s : clean S n x) (h : supported S n D y) (v : Agrees F x y) :
    P.difference J F x y =
      localPart P J p S B (loss F x y) + longPart P p S B D y := by
  let f := loss F x y
  let g := fun a => P.effective S a * average S f a + P.rest S a * f a
  let k := fun a => if a ∈ B then g a else 0
  have localSum : HasSum k (∑ a ∈ B, g a) := by
    have e : ∑ a ∈ B, g a = ∑ a ∈ B, k a := sum_congr rfl (fun i hi => by simp [k,hi])
    rw [e]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [k,hi]
  have eq (a : Site) : g a = k a + outside B (P.rest S) a * PeriodPath.core p f a +
      coupling P p S B D y a := by
    by_cases r : a ∈ B
    · simp [k,r,coupling,outside]
    simp only [k,r,ite_false,coupling,outside,zero_add]
    unfold g f
    rw [first s h a v]
    have w := second s h p a v
    linarith only [congrArg (fun t => P.rest S a * t) w]
  have w : Summable (fun a => P.rest S a * f a) := by
    simpa only [add_zero] using FilterSwap.weighted (PowerMask.rest_sum P u) F x y 0
  have r := ((FilterSwap.box_sum S F x y (PowerMask.effective_sum P S)).hasSum.add w.hasSum)
  have z := (localSum.add (collect P p u B f)).add (converges P p u B D y).hasSum
  have v' : HasSum g _ := r
  simp_rw [show g = _ from funext eq] at v'
  have e := v'.unique z
  have d := PowerMask.identity P u F x y J
  unfold localPart longPart
  unfold g f at e
  linarith only [d,e]

theorem tail (u : S.Nonempty) {ε : ℝ} (v : 0 < ε) :
    ∃ B : Finset Site, ∀ C : Finset Site, B ⊆ C →
      (∑' a : ↥((C : Set Site)ᶜ), budget P S a) < ε := by
  have h := (summable P u).hasSum.eventually
    (lt_mem_nhds (sub_lt_self (∑' a, budget P S a) v))
  obtain ⟨B,r⟩ := Filter.eventually_atTop.mp h
  refine ⟨B,fun C c => ?_⟩
  have e := (summable P u).sum_add_tsum_compl (s := C)
  have q : (∑' a, budget P S a) - ε < ∑ a ∈ C, budget P S a := r C c
  linarith only [e,q]

theorem small (p : 0 < n) (u : S.Nonempty) (B D : Finset Site) (y : Config) :
    |longPart P p S B D y| ≤
      (∑' a : ↥((B : Set Site)ᶜ), budget P S a) * D.card / 2 := by
  have s := converges P p u B D y
  have e : ∑ a ∈ B, coupling P p S B D y a = 0 :=
    sum_eq_zero fun i hi => by simp [coupling,outside,hi]
  rw [longPart,← s.sum_add_tsum_compl (s := B),e,zero_add,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let T := fun a : Site => a ∈ ((B : Set Site)ᶜ)
  have w := (summable P u).subtype T
  rw [← Real.norm_eq_abs,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (s.subtype T).norm).trans
    (Summable.tsum_le_tsum (fun a => by
      rw [Real.norm_eq_abs]
      exact estimate ..) (s.subtype T).norm (w.mul_right (D.card:ℝ)))

end Dipolar.TailSplit
