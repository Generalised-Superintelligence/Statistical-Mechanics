module

public import Dipolar.SurfaceLeak

/-!
# First moment after expanding the period differences

An individual translation in the path expansion can cross a cut
at an offset different from the original displacement. We keep the
offset in the counting argument. The cubic moment pays for both
the number of terms and their maximal travel distance.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteFilter
open Dipolar.LatticeDecay Dipolar.DefectChannels Dipolar.EdgeBoundary
open Dipolar.PeriodPath (tail)
open Dipolar.DefectCore (outside)

namespace Dipolar.CutRemainder

variable (P : Exponent)

variable {n : ℕ} {S : Finset Site}

def edge (D : Finset Site) (y : Config) (r : PeriodPath.Pair) :=
  jumps (exits D r.offset) y r

def cross (p : 0 < n) (D : Finset Site) (y : Config) (a : Site) :=
  ((tail p a).map (edge D y)).sum

def price (n : ℕ) (S : Finset Site) (a : Site) :=
  (8 * n : ℝ) * (scale a ^ 3 * |P.rest S a|)

theorem distance (p : 0 < n) (a : Site) (r : PeriodPath.Pair) (m : r ∈ tail p a) :
    (size r.offset:ℝ) ≤ 2 * n * scale a := by
  have h : size r.offset ≤ 2*n*(size a + 1) :=
    (PeriodPath.estimate p a r m).2.2.trans (by nlinarith)
  unfold scale
  exact_mod_cast h

theorem one_pair (p : 0 < n) (D : Finset Site) (y : Config)
    (a : Site) (r : PeriodPath.Pair) (m : r ∈ tail p a) :
    |edge D y r| ≤ 8 * n * scale a * perimeter D := by
  have h : ((exits D r.offset).card : ℝ) ≤ (size r.offset : ℝ) * perimeter D := by
    exact_mod_cast EdgeBoundary.count D r.offset
  have t := h.trans (mul_le_mul_of_nonneg_right (distance p a r m) (by positivity))
  exact (jumps_bound ..).trans (by linarith only [t])

theorem all_pairs (p : 0 < n) (D : Finset Site) (y : Config) (a : Site) :
    |cross p D y a| ≤ 8 * n * scale a ^ 3 * perimeter D := by
  have h (L : List PeriodPath.Pair) (incl : L ⊆ tail p a) :
      |(L.map (edge D y)).sum| ≤ (L.length:ℝ) * (8 * n * scale a * perimeter D) := by
    induction L with
    | nil => simp
    | cons r l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (abs_add_le ..).trans ((add_le_add
        (one_pair p D y a r (incl (List.mem_cons_self ..)))
        (ih (fun _ h => incl (List.mem_cons_of_mem r h)))).trans
          (le_of_eq (by ring)))
  have v : (↑(tail p a).length : ℝ) ≤ (size a : ℝ)^2 := by exact_mod_cast PeriodPath.short p a
  have u := v.trans (pow_le_pow_left₀ (by positivity) (show (size a:ℝ) ≤ scale a by
    unfold scale; linarith) 2)
  have w := positive a
  exact (h _ (List.Subset.refl _)).trans
    ((mul_le_mul_of_nonneg_right u (by positivity)).trans (le_of_eq (by ring)))

theorem positive (n : ℕ) (S : Finset Site) (a : Site) : 0 ≤ price P n S a := by
  have w := LatticeDecay.positive a
  unfold price
  positivity

theorem series (n : ℕ) (u : S.Nonempty) : Summable (price P n S) :=
  (PowerMask.cubic P u).mul_left _

theorem bounded (p : 0 < n) (S B D : Finset Site) (y : Config) (a : Site) :
    |outside B (P.rest S) a * cross p D y a| ≤ outside B (price P n S) a * perimeter D := by
  by_cases e : a ∈ B
  · simp [outside,e]
  simp [outside,e,abs_mul,price]
  exact (mul_le_mul_of_nonneg_left (all_pairs p D y a) (abs_nonneg _)).trans
    (le_of_eq (by ring))

end Dipolar.CutRemainder
