module

public import Continuum.ContourRate

/-!
# A dyadic partition at the two spectral endpoints
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole (line re im)
open Continuum.LogisticResolvent (den R scale slope)
open Continuum.LogisticTransform (ray path)
open Continuum.ResolventWeight (weight loss)
namespace Continuum.EndpointShells

open scoped Function

def r (n : ℕ) := (1/2:ℝ)^n

def shell (n : ℕ) :=
  { t : ℝ | r (n+1) < min t (1-t) ∧ min t (1-t) ≤ r n }

theorem positive (n : ℕ) : 0 < r n := by unfold r; positivity

theorem mono : Antitone r :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) h

theorem measurable (n : ℕ) : MeasurableSet (shell n) := by
  have c : Continuous (fun t : ℝ => min t (1-t)) := by fun_prop
  exact (isOpen_lt continuous_const c).measurableSet.inter
    (isClosed_le c continuous_const).measurableSet

theorem disjoint : Pairwise (Disjoint on shell) := by
  have a {n m : ℕ} (h : n < m) : Disjoint (shell n) (shell m) :=
    Set.disjoint_left.mpr fun _ x y => (not_le_of_gt x.1) (y.2.trans (mono h))
  intro n m k
  exact (lt_or_gt_of_ne k).elim a (fun h => (a h).symm)

theorem inside {n : ℕ} {t : ℝ} (k : t ∈ shell n) : t ∈ Ioo (0:ℝ) 1 := by
  have h := lt_min_iff.mp ((positive _).trans k.1)
  exact ⟨h.1,sub_pos.mp h.2⟩

theorem cover : ⋃ n, shell n = Ioo (0:ℝ) 1 := by
  refine Set.Subset.antisymm (iUnion_subset fun _ _ h => inside h) ?_
  intro t h
  have u := exists_pow_lt_of_lt_one (lt_min h.1 (sub_pos.mpr h.2))
    (by norm_num : (1/2:ℝ) < 1)
  have a : Nat.find u ≠ 0 := by
    intro e
    have f := Nat.find_spec u
    rw [e,pow_zero] at f
    exact h.2.not_ge (f.le.trans (min_le_left ..))
  apply mem_iUnion.mpr
  refine ⟨Nat.find u-1,?_⟩
  constructor
  · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero a)]
    exact Nat.find_spec u
  exact le_of_not_gt (Nat.find_min u (by omega))

theorem ends {n : ℕ} {t : ℝ} (k : t ∈ shell n) :
    t ∈ Icc (0:ℝ) (r n) ∨ t ∈ Icc (1-r n) 1 := by
  have w := inside k
  exact (min_le_iff.mp k.2).imp (fun h => ⟨w.1.le,h⟩) (fun h => ⟨by linarith,w.2.le⟩)

theorem weight_le {q t : ℝ} {n : ℕ} (k : t ∈ shell n) (p : q < 1) :
    weight q t ≤ (r n * (1/4))^(q-1) := by
  have x : 0 < r n * (1/4) := by have := positive n; positivity
  have u : r n * (1/4) ≤ t*(1-t) := by
    have l := lt_min_iff.mp k.1
    rw [show r (n+1) = r n*(1/2) by rw [r,r,pow_succ]] at l
    rcases le_total t (1/2:ℝ) with a|a
    · nlinarith [(inside k).1]
    · nlinarith [(inside k).2]
  exact Real.rpow_le_rpow_of_nonpos x u (sub_nonpos.mpr p.le)

def major (q M : ℝ) (n : ℕ) :=
  ((1/4:ℝ)^(q-1) * (2*M)) * ((1/2:ℝ)^(q/2))^n

theorem identity (q M : ℝ) (n : ℕ) :
    (r n*(1/4))^(q-1) * (2*M*(r n)^(1-q/2)) = major q M n := by
  have p := positive n
  rw [Real.mul_rpow p.le (by norm_num),major,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤1/2),
    mul_comm (q/2),Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤1/2)]
  change _ = _ * r n^(q/2)
  conv_rhs => rw [show q/2 = q-1+(1-q/2) by ring,Real.rpow_add p]
  ring

theorem summable {q : ℝ} (h : 0 < q) (M : ℝ) : Summable (major q M) :=
  (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
      (half_pos h))).mul_left _

end Continuum.EndpointShells
