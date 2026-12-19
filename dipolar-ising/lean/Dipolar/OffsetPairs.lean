module

public import Dipolar.PeriodMark
public import Dipolar.OffsetMass

/-!
# Pairing two period marks

For each actual offset, sum the signed period differences transported
there. This is an oriented interaction. Symmetrization will take place
only after summing over the original displacements.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteFilter
open Dipolar.PeriodMark Dipolar.PeriodPath Dipolar.DefectCore
open Dipolar.DefectChannels

namespace Dipolar.OffsetPairs

variable (P : Exponent)

def pulse (l : List Pair) (b : Site) (x y : Mark) :=
  (l.map fun z => if z.offset = b then x.diff (-z.first)*y.diff z.next else 0).sum

theorem price (l : List Pair) (b : Site) (x y : Mark) :
    |pulse l b x y| ≤ OffsetMass.charge l b := by
  induction l with
  | nil => simp [pulse,OffsetMass.charge]
  | cons r l ih =>
    simp only [pulse,OffsetMass.charge,List.map_cons,List.sum_cons] at ih ⊢
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    by_cases h : r.offset = b
    · simp only [h,↓reduceIte,abs_mul]
      exact (mul_le_mul (x.bound _) (y.bound _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    simp [h]

theorem empty_left (l : List Pair) (b : Site) (y : Mark) : pulse l b 0 y = 0 := by
  induction l with
  | nil => simp [pulse]
  | cons r l ih =>
    have : (0:Mark).diff = fun _ => 0 := rfl
    simp [pulse,this] at ih ⊢

theorem empty_right (l : List Pair) (b : Site) (x : Mark) : pulse l b x 0 = 0 := by
  induction l with
  | nil => simp [pulse]
  | cons r l ih =>
    have : (0:Mark).diff = fun _ => 0 := rfl
    simp [pulse,this] at ih ⊢

variable {n : ℕ} {S D : Finset Site} {y : Config}

def term (p : 0 < n) (S B : Finset Site) (b : Site) (x y : Mark) (a : Site) :=
  outside B (P.rest S) a * pulse (tail p a) b x y

def kernel (p : 0 < n) (S B : Finset Site) (b : Site) (x y : Mark) :=
  ∑' a, term P p S B b x y a

theorem bound (p : 0 < n) (S B : Finset Site) (b : Site) (x y : Mark) (a : Site) :
    ‖term P p S B b x y a‖ ≤ OffsetMass.term P p S B b a := by
  rw [Real.norm_eq_abs,term,abs_mul]
  exact mul_le_mul_of_nonneg_left (price ..) (abs_nonneg _)

theorem series (p : 0 < n) (u : S.Nonempty) (B : Finset Site) (b : Site) (x y : Mark) :
    Summable (term P p S B b x y) :=
  (OffsetMass.single P p u B b).of_norm_bounded (bound P p S B b x y)

theorem limit (p : 0 < n) (u : S.Nonempty) (B : Finset Site) (b : Site) (x y : Mark) :
    |kernel P p S B b x y| ≤ OffsetMass.kernel P p S B b := by
  rw [← Real.norm_eq_abs,kernel]
  have w := (series P p u B b x y).norm
  exact (norm_tsum_le_tsum_norm w).trans
    (w.tsum_le_tsum (bound P p S B b x y) (OffsetMass.single P p u B b))

theorem left (p : 0 < n) (S B : Finset Site) (b : Site) (y : Mark) :
    kernel P p S B b 0 y = 0 := by simp [kernel,term,empty_left]

theorem right (p : 0 < n) (S B : Finset Site) (b : Site) (x : Mark) :
    kernel P p S B b x 0 = 0 := by simp [kernel,term,empty_right]

end Dipolar.OffsetPairs
