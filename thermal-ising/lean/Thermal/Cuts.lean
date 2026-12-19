module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Cut inequalities and the resolvent of a distance

Any linear bound valid on sign matrices extends to the kernel
R / (R + d) for a distance in the cut cone. The finite maximization
argument below avoids constructing a law on cuts.
-/

@[expose] public section
open Finset
namespace Thermal.Cuts

variable {ι : Type*} [Fintype ι]

def sign (s : ι → Bool) (i : ι) : ℝ := if s i then -1 else 1
def pair (s : ι → Bool) (i j : ι) : ℝ := sign s i * sign s j

def Admissible (k : ι → ι → ℝ) : Prop :=
  ∀ (a : ι → ι → ℝ) (b : ℝ),
    (∀ s : ι → Bool, (∑ i, ∑ j, a i j * pair s i j) ≤ b) →
    (∑ i, ∑ j, a i j * k i j) ≤ b

def CutCone (d : ι → ι → ℝ) : Prop :=
  ∀ a : ι → ι → ℝ,
    (∀ s : ι → Bool, 0 ≤ ∑ i, ∑ j, a i j * (1 - pair s i j)) →
    0 ≤ ∑ i, ∑ j, a i j * d i j

def Positive (k : ι → ι → ℝ) : Prop :=
  ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, k i j * v i * v j

omit [Fintype ι] in
lemma prod_sign (s t : ι → Bool) (i : ι) :
    sign (fun a => xor (s a) (t a)) i = sign s i * sign t i := by
  unfold sign
  cases h : s i <;> cases g : t i <;> norm_num [h, g]

omit [Fintype ι] in
lemma prod_pair (s t : ι → Bool) (i j : ι) :
    pair (fun a => xor (s a) (t a)) i j = pair s i j * pair t i j := by
  simp only [pair, prod_sign]
  ring

lemma Admissible.mul {k l : ι → ι → ℝ} (hk : Admissible k) (hl : Admissible l) :
    Admissible (fun i j => k i j * l i j) := by
  intro a b ha
  simp only [← mul_assoc]
  apply hl (fun i j => a i j * k i j)
  intro s
  simp_rw [mul_right_comm (a _ _) (k _ _) (pair _ _ _)]
  apply hk (fun i j => a i j * pair s i j)
  intro t
  simpa only [prod_pair, mul_assoc] using ha (fun i => xor (s i) (t i))

lemma Admissible.positive {k : ι → ι → ℝ} (hk : Admissible k) : Positive k := by
  intro v
  have h := hk (fun i j => -(v i * v j)) 0 (by
    intro s
    have id : (∑ i, ∑ j, -(v i * v j) * pair s i j) =
        -((∑ i, v i * sign s i)^2) := by
      rw [sq, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold pair
      ring
    rw [id]
    exact neg_nonpos.mpr (sq_nonneg _))
  have id : (∑ i, ∑ j, -(v i * v j) * k i j) = -(∑ i, ∑ j, k i j * v i * v j) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rwa [id, neg_nonpos] at h

/-- A maximizer after damping can only improve when the damping is undone. -/
theorem CutCone.resolvent {d : ι → ι → ℝ} (hd : CutCone d)
    (nonneg : ∀ i j, 0 ≤ d i j) {R : ℝ} (r : 0 < R) :
    Admissible (fun i j => R / (R + d i j)) := by
  classical
  intro a b ha
  let f := fun i j => a i j * (R / (R + d i j))
  let score := fun s : ι → Bool => ∑ i, ∑ j, f i j * pair s i j
  obtain ⟨s, _, best⟩ := exists_max_image univ score univ_nonempty
  have improve : 0 ≤ ∑ i, ∑ j, f i j * pair s i j * d i j := by
    apply hd (fun i j => f i j * pair s i j)
    intro t
    simp only [mul_sub, mul_one, sum_sub_distrib]
    apply sub_nonneg.mpr
    simpa only [score, prod_pair, mul_assoc] using
      best (fun i => xor (s i) (t i)) (mem_univ _)
  have id : R * (∑ i, ∑ j, a i j * pair s i j) =
      R * score s + ∑ i, ∑ j, f i j * pair s i j * d i j := by
    simp only [score, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h : 0 < R + d i j := add_pos_of_pos_of_nonneg r (nonneg i j)
    unfold f
    field_simp
  have hbest : score s ≤ ∑ i, ∑ j, a i j * pair s i j := by
    apply le_of_mul_le_mul_left _ r
    linarith
  apply le_trans _ (hbest.trans (ha s))
  simpa [score, pair, sign, f] using best (fun _ => false) (mem_univ _)

end Thermal.Cuts
#print axioms Thermal.Cuts.CutCone.resolvent
#print axioms Thermal.Cuts.Admissible.positive
