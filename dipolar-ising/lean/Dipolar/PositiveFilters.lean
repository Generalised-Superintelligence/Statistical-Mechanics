module

public import Dipolar.IntegerFilter

/-!
# Positive polynomials of the normalized filters

For a nonempty filter the integral of its weight is at least twice the
absolute magnetization. Multiplying by a polynomial with nonnegative
coefficients preserves the estimate, with the value at one as factor.
This includes products in two different coordinate directions.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw Dipolar.IntegerFilter

namespace Dipolar.PositiveFilters

inductive Positive : (ℝ → ℝ) → Prop
  | const {c : ℝ} (p : 0 ≤ c) : Positive (fun _ => c)
  | add {f g : ℝ → ℝ} (p : Positive f) (q : Positive g) : Positive (fun u => f u + g u)
  | scale {f : ℝ → ℝ} {c : ℝ} (p : 0 ≤ c) (q : Positive f) : Positive (fun u => c * f u)
  | step {f : ℝ → ℝ} (p : Positive f) : Positive (fun u => u * f u)

variable {f g : ℝ → ℝ}

theorem Positive.continuous (p : Positive f) : Continuous f := by
  induction p with
  | const _ => exact continuous_const
  | add _ _ ih ig => exact ih.add ig
  | scale _ _ ih => exact continuous_const.mul ih
  | step _ ih => exact continuous_id.mul ih

theorem Positive.nonnegative (p : Positive f) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  induction p with
  | const h => exact h
  | add _ _ ih ig => exact add_nonneg ih ig
  | scale h _ ih => exact mul_nonneg h ih
  | step _ ih => exact mul_nonneg hu ih

theorem Positive.mul (p : Positive f) (q : Positive g) : Positive (fun u => f u * g u) := by
  induction p with
  | const h => exact .scale h q
  | add _ _ ih ig => simp only [add_mul]; exact .add ih ig
  | scale h _ ih => simp only [mul_assoc]; exact .scale h ih
  | step _ ih => simp only [mul_assoc]; exact .step ih

def X (a : Site) (t : Space) := 1 + mode a t

@[fun_prop] theorem continuous_X (a : Site) : Continuous (X a) :=
  continuous_const.add (continuous_mode _)

variable {ν : ProbabilityMeasure Space}

theorem integrated {F G : Space → ℝ} (ν : ProbabilityMeasure Space)
    (hf : Continuous F) (hg : Continuous G) :
    (∫ t, F t + G t ∂(ν : Measure Space)) =
      (∫ t, F t ∂(ν : Measure Space)) + ∫ t, G t ∂(ν : Measure Space) :=
  integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

def Controls (ν : ProbabilityMeasure Space) (F : Space → ℝ) (b : ℝ) :=
  Continuous F ∧
    ∀ l : List Site, l ≠ [] → b ≤ ∫ t, weight l t * F t ∂(ν : Measure Space)

theorem constant {μ : Measure Config} [IsProbabilityMeasure μ] (inv : Invariant μ)
    (p : Represents (pair μ) ν) : Controls ν (fun _ => 1) (2 * |magnetization μ|) := by
  refine ⟨continuous_const,fun l ne => ?_⟩
  simp only [mul_one]
  exact IntegerFilter.lower inv p l ne

theorem lift {F : Space → ℝ} {b : ℝ} (r : Controls ν F b) (p : Positive f) (a : Site) :
    Controls ν (fun t => f (X a t) * F t) (f 1 * b) := by
  refine ⟨(p.continuous.comp (continuous_X a)).mul r.1,?_⟩
  induction p with
  | const h =>
    intro l ne
    simp_rw [mul_left_comm (weight l _) _ (F _)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (r.2 l ne) h
  | @add f g pf pg ih ig =>
    intro l ne
    simp only [add_mul,mul_add]
    rw [integrated ν]
    · exact add_le_add (ih l ne) (ig l ne)
    · exact (continuous_weight l).mul ((pf.continuous.comp (continuous_X a)).mul r.1)
    · exact (continuous_weight l).mul ((pg.continuous.comp (continuous_X a)).mul r.1)
  | @scale f c h _ ih =>
    intro l ne
    simp only [mul_assoc c,mul_left_comm (weight l _) c]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ih l ne) h
  | @step f _ ih =>
    intro l ne
    have e (t : Space) : weight l t * (X a t * f (X a t) * F t) =
        weight (a::l) t * (f (X a t) * F t) := by
      simp only [weight,X]
      ring
    simp_rw [e,one_mul]
    exact ih _ (List.cons_ne_nil a l)

theorem polynomial {μ : Measure Config} [IsProbabilityMeasure μ] (inv : Invariant μ)
    (p : Represents (pair μ) ν) (pf : Positive f) (pg : Positive g)
    (a b : Site) (l : List Site) (ne : l ≠ []) :
    f 1 * g 1 * (2 * |magnetization μ|) ≤
      ∫ t, weight l t * (f (X a t) * g (X b t)) ∂(ν : Measure Space) := by
  have h := (lift (lift (constant inv p) pg b) pf a).2 l ne
  simpa only [mul_one,mul_assoc] using h

end Dipolar.PositiveFilters
