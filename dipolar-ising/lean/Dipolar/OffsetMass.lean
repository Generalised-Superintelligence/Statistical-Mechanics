module

public import Dipolar.SurfaceSplit
public import Dipolar.BoundaryBudget

/-!
# Moving the remainder to its true interaction offsets

A displacement in the tail gives a list of period differences. Several
entries can have the same offset. We charge every occurrence separately
and then sum in the original displacement. The resulting kernel has a
small first moment even when the period paths are chosen arbitrarily.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.LatticeDecay Dipolar.PeriodPath
open Dipolar.FiniteFilter Dipolar.DefectCore Dipolar.BoundaryBudget
namespace Dipolar.OffsetMass

variable (P : Exponent)

def charge (l : List Pair) (b : Site) :=
  (l.map (fun r => if r.offset = b then (4:ℝ) else 0)).sum

variable {n : ℕ} {S B : Finset Site}

theorem nn (l : List Pair) (b : Site) : 0 ≤ charge l b := by
  induction l with
  | nil => simp [charge]
  | cons r l ih =>
    change 0 ≤ (if r.offset = b then (4:ℝ) else 0) + charge l b
    exact add_nonneg (by split <;> norm_num) ih

theorem one_row (p : 0 < n) (a : Site) (T : Finset Site) (l : List Pair) (e : l ⊆ tail p a) :
    ∑ b ∈ T, scale b * charge l b ≤ l.length * (16*n*scale a) := by
  induction l with
  | nil => simp [charge]
  | cons r l ih =>
    have u := CutRemainder.distance p a r (e (List.mem_cons_self ..))
    have t : 1 ≤ (n:ℝ)*scale a :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast p) (LatticeDecay.one a)
    have h : ∑ b ∈ T, scale b * (if r.offset = b then (4:ℝ) else 0) ≤ 16*n*scale a := by
      simp only [mul_ite,mul_zero,sum_ite_eq]
      have v : scale r.offset = (size r.offset:ℝ)+1 := rfl
      split <;> linarith only [v,u,t]
    have c (b : Site) : charge (r::l) b = (if r.offset = b then 4 else 0) + charge l b := rfl
    simp_rw [c,mul_add,sum_add_distrib]
    rw [List.length_cons,Nat.cast_succ]
    linarith only [h,ih (fun _ m => e (List.mem_cons_of_mem r m))]

theorem row (p : 0 < n) (a : Site) (T : Finset Site) :
    ∑ b ∈ T, scale b * charge (tail p a) b ≤ 16*n*scale a^3 := by
  have v : (↑(tail p a).length : ℝ) ≤ (size a : ℝ)^2 := by exact_mod_cast PeriodPath.short p a
  have d := v.trans (pow_le_pow_left₀ (by positivity) (show (size a:ℝ) ≤ scale a by
    unfold scale; linarith) 2)
  have w := LatticeDecay.positive a
  exact (one_row p a T _ (List.Subset.refl _)).trans
    ((mul_le_mul_of_nonneg_right d (by positivity)).trans (le_of_eq (by ring)))

def rate (n : ℕ) (S B : Finset Site) := outside B (fun a => 2 * CutRemainder.price P n S a)

def term (p : 0 < n) (S B : Finset Site) (b a : Site) :=
  |outside B (P.rest S) a| * charge (tail p a) b

def kernel (p : 0 < n) (S B : Finset Site) (b : Site) := ∑' a, term P p S B b a

theorem pos (p : 0 < n) (S B : Finset Site) (b a : Site) : 0 ≤ term P p S B b a :=
  mul_nonneg (abs_nonneg _) (nn ..)

theorem positive (p : 0 < n) (S B : Finset Site) (b : Site) : 0 ≤ kernel P p S B b :=
  tsum_nonneg (pos P p S B b)

theorem series (n : ℕ) (u : S.Nonempty) (B : Finset Site) : Summable (rate P n S B) :=
  SurfaceSplit.removed ((CutRemainder.series P n u).mul_left 2) _

theorem bound (p : 0 < n) (S B T : Finset Site) (a : Site) :
    ∑ b ∈ T, scale b * term P p S B b a ≤ rate P n S B a := by
  by_cases h : a ∈ B
  · simp [term,rate,outside,h]
  simp only [term,rate,outside,h,↓reduceIte]
  simp_rw [mul_left_comm (scale _) |P.rest S a|,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (row p a T) (abs_nonneg _)).trans
    (le_of_eq (by unfold CutRemainder.price; ring))

theorem single (p : 0 < n) (u : S.Nonempty) (B : Finset Site) (b : Site) :
    Summable (term P p S B b) := by
  refine (series P n u B).of_nonneg_of_le (pos P p S B b) fun a => ?_
  have v := bound P p S B {b} a
  rw [sum_singleton] at v
  exact (le_mul_of_one_le_left (pos ..) (LatticeDecay.one b)).trans v

theorem cost (p : 0 < n) (u : S.Nonempty) (B T : Finset Site) :
    ∑ b ∈ T, scale b * kernel P p S B b ≤ mass (rate P n S B) := by
  have f (b : Site) (_ : b ∈ T) := (single P p u B b).mul_left (scale b)
  simp only [kernel,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum f]
  exact (summable_sum f).tsum_le_tsum (bound P p S B T) (series P n u B)

theorem moment (p : 0 < n) (u : S.Nonempty) (B : Finset Site) :
    Summable fun b => scale b * kernel P p S B b :=
  summable_of_sum_le (fun b => mul_nonneg (LatticeDecay.positive b).le (positive ..)) (cost P p u B)

theorem total (p : 0 < n) (u : S.Nonempty) (B : Finset Site) :
    mass (kernel P p S B) ≤ mass (rate P n S B) := by
  have f := moment P p u B
  exact (BoundaryBudget.summable (fromFirst (positive P p S B) f) |>.tsum_le_tsum
    (fun i => le_mul_of_one_le_left (positive P p S B i) (LatticeDecay.one i)) f).trans
      (le_of_tendsto f.hasSum (Filter.Eventually.of_forall (cost P p u B)))

end Dipolar.OffsetMass
