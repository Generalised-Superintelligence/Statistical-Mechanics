module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite Gibbs systems

A score is minus the energy. We prove the supporting inequality directly
from the scalar exponential, then use invariance of the partition function
under a permutation to obtain passivity. The inverse temperature can vary
with the volume.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace Thermal.Gibbs

variable {Ω : Type*} [Fintype Ω]
variable (β : ℝ) (h : Ω → ℝ)

def Z : ℝ := ∑ x, exp (β * h x)
def weight (x : Ω) := exp (β * h x) / Z β h
def avg (f : Ω → ℝ) := ∑ x, weight β h x * f x
def free := log (Z β h) / β

lemma add (f g : Ω → ℝ) :
    avg β h (fun x => f x + g x) = avg β h f + avg β h g := by
  simp [avg, mul_add, sum_add_distrib]

lemma sub (f g : Ω → ℝ) :
    avg β h (fun x => f x - g x) = avg β h f - avg β h g := by
  simp [avg, mul_sub, sum_sub_distrib]

lemma scale (a : ℝ) (f : Ω → ℝ) :
    avg β h (fun x => a * f x) = a * avg β h f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

lemma total {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) :
    avg β h (fun x => ∑ i, f i x) = ∑ i, avg β h (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

variable [Nonempty Ω]

lemma Zpos : 0 < Z β h := sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma weights : ∑ x, weight β h x = 1 := by
  unfold weight
  rw [← sum_div]
  exact div_self (Zpos β h).ne'

lemma const (c : ℝ) : avg β h (fun _ => c) = c := by
  rw [avg, ← sum_mul, weights, one_mul]

lemma mono {f g : Ω → ℝ} (le : ∀ x, f x ≤ g x) : avg β h f ≤ avg β h g := by
  have z := Zpos β h
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i)
    (div_nonneg (exp_pos _).le z.le)

lemma bounded {f : Ω → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c) : |avg β h f| ≤ c := by
  rw [abs_le]
  constructor
  · simpa only [const] using mono β h (fun i => (abs_le.mp (hc i)).1)
  · simpa only [const] using mono β h (fun i => (abs_le.mp (hc i)).2)

private lemma exp_support (y : ℝ) : y ≤ exp y - 1 := by
  linarith [add_one_le_exp y]

/-- Supporting plane for the free energy in the pressure convention. -/
theorem support (g : Ω → ℝ) (temp : 0 < β) :
    free β h + avg β h (fun i => g i - h i) ≤ free β g := by
  let c := log (Z β g) - log (Z β h)
  have hh (i) : weight β h i * (β * (g i - h i) - c) ≤ weight β g i - weight β h i := by
    have exactRatio :
        weight β h i * exp (β * (g i - h i) - c) = weight β g i := by
      unfold weight c
      rw [exp_sub, exp_sub, exp_log (Zpos _ _), exp_log (Zpos _ _),
        mul_sub, exp_sub]
      have zh := Zpos β h
      have zg := Zpos β g
      have eh := exp_pos (β * h i)
      field_simp
    have e := mul_le_mul_of_nonneg_left (exp_support (β * (g i - h i) - c))
      (show 0 ≤ weight β h i from div_nonneg (exp_pos _).le (Zpos _ _).le)
    rwa [mul_sub _ (exp _) 1, exactRatio, mul_one] at e
  have r : avg β h (fun i => β * (g i - h i) - c) ≤ 0 := by
    exact le_trans (sum_le_sum (s := univ) (fun i _ => hh i))
      (by rw [sum_sub_distrib, weights, weights, sub_self])
  rw [sub, scale, const] at r
  unfold c at r
  unfold free
  rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ temp]
  linarith

/-- A permutation of configurations cannot increase the expected score. -/
theorem passive (e : Equiv.Perm Ω) (temp : 0 < β) :
    avg β h (fun x => h (e x) - h x) ≤ 0 := by
  have eq : Z β (h ∘ e) = Z β h := Equiv.sum_comp e (fun x => exp (β * h x))
  have r := support β h (h ∘ e) temp
  simp only [free, eq, Function.comp_apply] at r
  linarith

variable {Ω' : Type*} [Fintype Ω'] [Nonempty Ω'] (g : Ω' → ℝ)

def joint (x : Ω × Ω') := h x.1 + g x.2

omit [Nonempty Ω] [Nonempty Ω'] in
lemma Z_joint : Z β (joint h g) = Z β h * Z β g := by
  simp only [Z, Fintype.sum_prod_type, joint, mul_add, exp_add, sum_mul, mul_sum]
  rw [sum_comm]

omit [Nonempty Ω] [Nonempty Ω'] in
lemma factor (x : Ω × Ω') :
    weight β (joint h g) x = weight β h x.1 * weight β g x.2 := by
  simp only [weight, Z_joint, joint, mul_add, exp_add, div_mul_div_comm]

omit [Nonempty Ω] in
lemma marginal_left (f : Ω → ℝ) :
    avg β (joint h g) (fun x => f x.1) = avg β h f := by
  rw [avg, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [factor, ← sum_mul, ← mul_sum, weights, mul_one]

omit [Nonempty Ω'] in
lemma marginal_right (f : Ω' → ℝ) :
    avg β (joint h g) (fun x => f x.2) = avg β g f := by
  rw [avg, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [factor, ← sum_mul, weights, one_mul]

end Thermal.Gibbs
#print axioms Thermal.Gibbs.support
#print axioms Thermal.Gibbs.passive
