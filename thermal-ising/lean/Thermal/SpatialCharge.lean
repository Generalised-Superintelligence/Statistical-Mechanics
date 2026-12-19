module

public import Thermal.Feedback
public import Thermal.Reveal
public import Thermal.PairBudget

/-!
# A common charge for all finite boxes

The matrix of fence events and the absolute interaction matrix are
uniform in the box. Resolving them once gives a summable covariance
bound, even when the catalogue of available objects changes.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Hulls Thermal.HullGas Thermal.Occupancy Thermal.SpatialDeletion
open Thermal.MatrixMass Thermal.Feedback

namespace Thermal.SpatialCharge

variable {I Γ : Type} [DecidableEq I]

def weight (X : I → I → ℝ) (T : Finset I) (L : ℝ) (i : I) := L * ∑ j ∈ T, X i j

def localCost (T : Finset I) (L : ℝ) (i : I) := if i ∈ T then L else 0

variable {H M : I → I → ℝ} {a b L : ℝ} (T : Finset I) (p : Small H M a b)

omit [DecidableEq I] in
theorem positive {X : I → I → ℝ} (x : Bound X a) (q : 0 ≤ L) (i : I) :
    0 ≤ weight X T L i := mul_nonneg q (sum_nonneg fun _ _ => x.nn ..)

omit [DecidableEq I] in
theorem associate (S : Finset I) (i : I) :
    ∑ k ∈ S, H i k * weight M T L k = L * ∑ j ∈ T, product S H M i j := by
  unfold weight product
  rw [sum_comm (s := T)]
  simp only [mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm ..

include p in
theorem transfer (q : 0 ≤ L) (S : Finset I) (i : I) :
    ∑ k ∈ S, H i k * weight (solution H M).2 T L k ≤ weight (solution H M).1 T L i := by
  rw [associate]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => (dominates p S).1 i j) q

include p in
theorem response (q : 0 ≤ L) (S : Finset I) (i : I) :
    localCost T L i + weight (solution H M).1 T L i +
      (∑ k ∈ S, M i k * (2 * weight (solution H M).1 T L k)) ≤ weight (solution H M).2 T L i := by
  have r : localCost T L i = L * ∑ j ∈ T, dirac i j := by
    simp [localCost,dirac,mul_ite]
  have t := mul_le_mul_of_nonneg_left (sum_le_sum (s := T)
    (fun j _ => (dominates p S).2 i j)) q
  rw [r]
  simp only [mul_left_comm (M i _) (2:ℝ),← mul_sum,associate]
  simp only [step,sum_add_distrib,← mul_sum,mul_add] at t
  rw [mul_left_comm 2 L]
  exact t

variable [Fintype Γ] [DecidableEq Γ] {G : Model I Γ}
variable {valid : Finset I → (Γ → ℝ) → Prop}

structure Input (G : Model I Γ) (valid : Finset I → (Γ → ℝ) → Prop) (H M : I → I → ℝ) :
    Prop where
  shrink : ∀ {D h E}, valid D h → E ⊆ D → valid E h
  fix : ∀ {D h}, valid D h → ∀ g, G.body g ⊆ D → ∀ t ∈ Set.Icc (0:ℝ) 1,
    valid (D \ G.fence g) (shift h (G.link g) t)
  interaction : PairBudget.controls G (fun i j => M j i) G.link
  cover : ∀ {D h}, valid D h → ∀ i ∈ D, ∀ k,
    ∑ g ∈ choices G D i, (if k ∈ G.fence g then chance G D h g else 0) ≤ H i k

omit [DecidableEq Γ] [Fintype Γ] in
theorem swap (C : Finset Γ) (f : Γ → ℝ) (d : I → ℝ) :
    ∑ g ∈ C, f g * (∑ k ∈ G.fence g, d k) =
      ∑ k ∈ C.biUnion G.fence, (∑ g ∈ C, (if k ∈ G.fence g then f g else 0)) * d k := by
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := C.biUnion G.fence)]
  refine sum_congr rfl fun g m => ?_
  have e : (C.biUnion G.fence).filter (fun k => k ∈ G.fence g) = G.fence g :=
    Finset.ext fun k => mem_filter.trans ⟨And.right,fun a => ⟨mem_biUnion.mpr ⟨g,m,a⟩,a⟩⟩
  rw [← sum_filter,e,mul_sum]

include p in
theorem spatial (w : Input G valid H M) (q : 0 ≤ L) :
    Control G valid (localCost T L) (weight (solution H M).1 T L) (weight (solution H M).2 T L) := by
  have nn := positive T (Feedback.finite p).1 q
  refine ⟨nn,fun {_ _ _} => w.shrink,fun {_ _} => w.fix,?_,?_⟩
  · intro D g _
    refine ⟨PairBudget.rows G (fun i j => M j i) g,fun _ => sum_nonneg fun _ _ => p.field.nn ..,?_,?_⟩
    · intro k m
      exact w.interaction g k
        (disjoint_left.mpr fun i x y => (mem_sdiff.mp (m y)).2 (G.inside g x))
    simp only [PairBudget.rows,sum_mul]
    rw [sum_comm (s := D \ G.fence g),← sum_add_distrib]
    refine le_trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (G.inside g)
      (fun k _ _ => sum_nonneg fun j _ => mul_nonneg (p.field.nn k j)
        (mul_nonneg (by norm_num) (nn j))))) ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => response T p q _ i
  · intro D h z i m
    rw [swap]
    exact (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      (w.cover z i m k) (positive T (Feedback.finite p).2 q k)).trans (transfer T p q _ i)

end Thermal.SpatialCharge
