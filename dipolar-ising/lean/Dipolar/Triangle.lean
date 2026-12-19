module

public import Dipolar.StripeTheorem

/-!
# Three-spin tests in a stationary spectral measure

An odd sum of three spins cannot vanish. This gives the triangle
inequality in either choice of signs. On a line, changing the middle
sign gives the increment of the distance deficit. Across the two
axes we use the same sign and average two reflected triangles.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open Dipolar.Torus Dipolar.Stationary Dipolar.SpectralLaw
open Dipolar.PlaneKernel (Site)
open Dipolar.Corners (east north)

namespace Dipolar.Triangle

def cross (i j : ℕ) (k : Space) := mode (i,0) k * mode (0,j) k
def face (a b : ℕ) (k : Space) :=
  1 + cross a (a+b) k + cross (a+b) a k + cross b b k
def loss (i : ℕ) (k : Space) := (1 - mode (i,0) k) + (1 - mode (0,i) k)
def excess (i : ℕ) (k : Space) := i * loss 1 k - loss i k

@[fun_prop] theorem cont_cross (i j : ℕ) : Continuous (cross i j) :=
  (Torus.continuous _).mul (Torus.continuous _)

@[fun_prop] theorem cont_face (a b : ℕ) : Continuous (face a b) := by unfold face; fun_prop
@[fun_prop] theorem cont_loss (i : ℕ) : Continuous (loss i) := by unfold loss; fun_prop
@[fun_prop] theorem cont_excess (i : ℕ) : Continuous (excess i) := by unfold excess; fun_prop

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}

theorem three (inv : Invariant μ) (u v : Site) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    0 ≤ 1 + s * pair μ u + pair μ v + s * pair μ (v-u) := by
  have z : 0 ≤ ∫ x, 1 + s * (spin 0 x * spin u x) + spin 0 x * spin v x +
      s * (spin u x * spin v x) ∂μ := by
    apply integral_nonneg
    intro x
    simp only [Pi.zero_apply,spin]
    rcases hs with rfl|rfl <;> split_ifs <;> norm_num
  rw [Corners.add,Corners.add,Corners.add,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul,centered inv u v] at z <;> try fun_prop
  exact z

omit [IsProbabilityMeasure μ] in
theorem cross_mean (p : Represents (pair μ) ν) (i j : ℕ) :
    (∫ k, cross i j k ∂(ν : Measure Space)) =
      (pair μ (i,j) + pair μ (i,-(j:ℤ)))/2 := by
  simp only [cross,product,integral_div,
    integral_add (Torus.integrable _) (Torus.integrable _),show ∀ z, (∫ k, mode z k ∂(ν : Measure Space)) = pair μ z from p,Prod.mk_add_mk,Prod.mk_sub_mk,
    add_zero,zero_add,sub_zero,zero_sub]

theorem nonnegative (inv : Invariant μ) (p : Represents (pair μ) ν) (a b : ℕ) :
    0 ≤ ∫ k, face a b k ∂(ν : Measure Space) := by
  have h := three inv (a,a+b) (a+b,a) (Or.inl rfl)
  have g := three inv (a,-((a:ℤ)+b)) (a+b,-(a:ℤ)) (Or.inl rfl)
  have e : ((a+b,a):Site) - ((a,a+b):Site) = ((b:ℤ),-(b:ℤ)) := by ext <;> simp
  have f : ((a+b,-(a:ℤ)):Site) - ((a,-((a:ℤ)+b)):Site) = ((b:ℤ),(b:ℤ)) := by ext <;> simp
  rw [e] at h
  rw [f] at g
  unfold face
  rw [FirstIntegral.split,FirstIntegral.split,FirstIntegral.split,
    integral_const,probReal_univ,one_smul,cross_mean p,cross_mean p,cross_mean p] <;> try fun_prop
  push_cast
  linarith only [h,g]

theorem monotone_step (inv : Invariant μ) (p : Represents (pair μ) ν) (i : ℕ) :
    (∫ k, excess i k ∂(ν : Measure Space)) ≤ ∫ k, excess (i+1) k ∂(ν : Measure Space) := by
  have h := three inv (1,0) ((i:ℤ)+1,0) (Or.inr rfl)
  have g := three inv (0,1) (0,(i:ℤ)+1) (Or.inr rfl)
  simp only [Prod.mk_sub_mk,add_sub_cancel_right,sub_zero] at h g
  have e (j : ℕ) : (∫ k, excess j k ∂(ν : Measure Space)) =
      j * ((1-pair μ (1,0)) + (1-pair μ (0,1))) -
      ((1-pair μ (j,0)) + (1-pair μ (0,j))) := by
    unfold excess loss
    rw [integral_sub,integral_const_mul,FirstIntegral.split,FirstIntegral.split] <;>
      try first | exact LinearFilter.integrable (by fun_prop) | fun_prop
    simp only [integral_sub (integrable_const _) (Torus.integrable _),integral_const,
      probReal_univ,one_smul,Nat.cast_one]
    rw [p,p,p,p]
  rw [e,e]
  push_cast
  linarith only [h,g]

theorem monotone (inv : Invariant μ) (p : Represents (pair μ) ν) :
    Monotone fun i => ∫ k, excess i k ∂(ν : Measure Space) :=
  monotone_nat_of_le_succ (monotone_step inv p)

theorem one (k : Space) : excess 1 k = 0 := by simp [excess]

end Dipolar.Triangle
