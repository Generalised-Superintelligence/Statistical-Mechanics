module

public import Dipolar.StripeContact
public import Dipolar.Triangle

/-!
# Redistributing long jumps among three-spin inequalities

The choice of triangle is a parameter. Each endpoint must be nonzero
and no longer than h. Tail dominance then transfers every increasing
axial cost that vanishes at one. In particular it transfers the expected
excess defined by the three collinear spins.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open Dipolar.Torus Dipolar.Stationary Dipolar.SpectralLaw
open Dipolar.Triangle Dipolar.HermiteWeights

namespace Dipolar.TriangleLift

def small (b : ℕ → ℕ) (i : ℕ) := i - b i
def Legal (h : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ i ∈ long h, small b i ∈ short h ∧ b i ∈ short h

def balance (h : ℕ) (b : ℕ → ℕ) (f : ℕ → ℝ) :=
  (∑ i ∈ short h, H h i * f i) -
    ∑ i ∈ long h, H h i * (f (small b i) + f (b i))
def step (j i : ℕ) : ℝ := if j < i then 1 else 0
def Dominates (h : ℕ) (b : ℕ → ℕ) := ∀ j ∈ Ico 1 h, 0 ≤ balance h b (step j)
def Q (h : ℕ) (b : ℕ → ℕ) (k : Space) :=
  balance h b (fun n => excess n k) +
    ∑ i ∈ long h, H h i * face (small b i) (b i) k

variable {h : ℕ} {b : ℕ → ℕ}

def split (h i : ℕ) := h - (2*h-i)/4

theorem legal (h : ℕ) : Legal h (split h) := by
  intro i hi
  obtain ⟨a,d⟩ := mem_Ico.mp hi
  simp only [short,mem_Ico,small,split]
  omega

theorem lengths (l : Legal h b) {i : ℕ} (u : i ∈ long h) : small b i + b i = i := by
  have a := (mem_Ico.mp (l i u).2).2
  have c := (mem_Ico.mp u).1
  unfold small
  omega

theorem layers (f : ℕ → ℝ) (e : f 1 = 0) {i : ℕ} (u : i ∈ short h) :
    f i = ∑ j ∈ Ico 1 h, step j i * (f (j+1)-f j) := by
  obtain ⟨p,q⟩ := mem_Ico.mp u
  have t := sum_Ico_sub f p
  rw [e,sub_zero] at t
  rw [← t]
  refine (sum_congr rfl ?_).trans (sum_subset (Ico_subset_Ico_right
    (by omega : i ≤ h)) ?_)
  · intro j hj
    simp [step,(mem_Ico.mp hj).2]
  · intro j hj x
    have d : ¬ j < i := fun q => x (mem_Ico.mpr ⟨(mem_Ico.mp hj).1,q⟩)
    simp [step,d]

theorem transfer (l : Legal h b) (d : Dominates h b) {f : ℕ → ℝ}
    (m : Monotone f) (e : f 1 = 0) : 0 ≤ balance h b f := by
  have a : balance h b f =
      ∑ j ∈ Ico 1 h, balance h b (step j) * (f (j+1)-f j) := by
    unfold balance
    simp only [sub_mul,sum_sub_distrib,sum_mul]
    congr 1
    · rw [sum_comm (s := Ico 1 h)]
      refine sum_congr rfl fun i hi => ?_
      rw [layers f e hi,mul_sum]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    · rw [sum_comm (s := Ico 1 h)]
      refine sum_congr rfl fun i hi => ?_
      rw [layers f e (l i hi).1,layers f e (l i hi).2,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  rw [a]
  exact sum_nonneg fun j hj => mul_nonneg (d j hj) (sub_nonneg.mpr (m (Nat.le_succ _)))

@[fun_prop] theorem contQ (h : ℕ) (b : ℕ → ℕ) : Continuous (Q h b) := by
  unfold Q balance; fun_prop

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}

theorem nonnegative (l : Legal h b) (d : Dominates h b) (inv : Invariant μ)
    (p : Represents (pair μ) ν) : 0 ≤ ∫ k, Q h b k ∂(ν : Measure Space) := by
  have a := transfer l d (Triangle.monotone inv p) (by simp [Triangle.one])
  have t (s : Finset ℕ) (g : ℕ → Space → ℝ) (u : ∀ i, Continuous (g i)) :
      (∫ k, ∑ i ∈ s, H h i * g i k ∂(ν : Measure Space)) =
        ∑ i ∈ s, H h i * ∫ k, g i k ∂(ν : Measure Space) := by
    rw [integral_finsetSum s (fun i _ => (LinearFilter.integrable (u i)).const_mul _)]
    simp only [integral_const_mul]
  unfold Q balance
  rw [FirstIntegral.split,integral_sub,
    t _ excess cont_excess,t _ (fun i k => excess (small b i) k + excess (b i) k) (by
      intro i; fun_prop),t _ (fun i => face (small b i) (b i)) (fun _ => cont_face _ _)] <;>
    try first | exact LinearFilter.integrable (by fun_prop) | fun_prop
  refine add_nonneg ?_ (sum_nonneg fun i hi => mul_nonneg
    (HermiteWeights.positive _ (by have := (mem_Ico.mp hi).1; omega))
    (Triangle.nonnegative inv p _ _))
  simp_rw [FirstIntegral.split (cont_excess _) (cont_excess _)]
  exact a

end Dipolar.TriangleLift
