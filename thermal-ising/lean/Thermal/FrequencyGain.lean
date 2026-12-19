module

public import Thermal.FirstLevel

/-!
# A second estimate of the occupation frequency

The first estimate controls the insertion error. We then charge
the exact energy of every bounded contour, even in the presence
of an admissible source. This improves the estimate used in the
next application of the insertion formula.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.Occupancy
open Thermal.ShapeSum Thermal.FillingCode Thermal.ShapeTail Thermal.VacancyScan
open Thermal.ActivityWindow Thermal.FirstLevel
open scoped Classical
namespace Thermal.FrequencyGain

variable {I Γ Λ : Type*} [Fintype Γ] [DecidableEq I] [DecidableEq Λ]
variable {G : Model I Γ} {D : Finset I} {s : Γ → Λ} {n : Λ → ℕ}
variable {K τ L α x y : ℝ} {m : ℕ} {a : Γ → ℝ} {S : Finset Γ}
variable [DecidableEq Γ] {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}

def total (m : ℕ) (K α τ x : ℝ) :=
  (exp x * 64^m) * multiplicity m K α + exp (-(m*(τ/2))) * budget K (τ/2)

omit [DecidableEq Γ] in
theorem tail_size (l : Layout G s n K) (t : 0 ≤ τ) (e : ratio K (τ/2) < 1)
    {p : Γ → ℝ} (a : ∀ g, 0 ≤ p g) (b : rare s n τ p) (m : ℕ) (i : I) :
    ∑ g ∈ hit G i, rest s n m p g * size G g ≤ exp (-(m*(τ/2))) * budget K (τ/2) := by
  have v (g : Γ) : 0 ≤ rest s n m p g := by unfold rest; split; exact le_rfl; exact a g
  have z := FillingCode.weighted l e (fun g => mul_nonneg (exp_pos _).le (v g))
    (expensive t a b m) i (a := size G) zero_le_one
    (fun g => by rw [one_mul]; exact fence l g)
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _),mul_sum]
  rw [one_mul] at z
  exact le_trans (sum_le_sum fun g _ => (show _ ≤ size G g * (exp (m*(τ/2))*rest s n m p g)
    from (by ring_nf; exact le_rfl))) z

omit [DecidableEq Γ] in
theorem combine (l : Layout G s n K) (t : 0 ≤ τ) (e : ratio K (τ/2) < 1)
    (t₀ : 0 ≤ α) (e₀ : ratio K α < 1) {p : Γ → ℝ}
    (a : ∀ g, 0 ≤ p g) (b : rare s n τ p)
    (j : ∀ g, short s n m g → p g ≤ exp x) (i : I) :
    ∑ g ∈ choices G D i, p g * size G g ≤ total m K α τ x := by
  let q (g : Γ) := if short s n m g then p g * size G g else 0
  have u (g : Γ) : q g ≤ if short s n m g then exp x * 64^m else 0 := by
    unfold q
    split
    next h =>
      exact mul_le_mul (j _ h) ((fence l g).trans (pow_le_pow_right₀ (by norm_num) h))
        (zero_le_one.trans (HullBounds.one G g)) (exp_pos _).le
    exact le_rfl
  have f := small_count l t₀ e₀ (by positivity) u i
  have k : choices G D i ⊆ hit G i := fun g h =>
    mem_filter.mpr ⟨mem_univ _,((allowed ..).mp h).2⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg k
    (fun g _ _ => mul_nonneg (a g) (zero_le_one.trans (HullBounds.one G g)))) ?_
  have z (g : Γ) : p g * size G g = q g + rest s n m p g * size G g := by
    unfold q rest
    split <;> simp
  simp_rw [z]
  rw [sum_add_distrib]
  exact add_le_add f (tail_size l t e a b m i)

theorem improve (u : Dilute G valid η B) (l : Layout G s n K)
    (t : 0 ≤ τ) (e : ratio K (τ/2) < 1) (t₀ : 0 ≤ α) (e₀ : ratio K α < 1)
    (b : ∀ {D h}, valid D h → rare s n τ (chance G D h))
    (j : ∀ {D h}, valid D h → ∀ g, G.body g ⊆ D → short s n m g →
      G.cost g + h g + (2+B)*η*size G g ≤ x)
    (z : 0 ≤ y) (w : (2+3*B)*y ≤ 1) (r : total m K α τ x ≤ y) :
    Dilute G valid y B := by
  refine ⟨z,u.cost,w,u.restrict,u.freeze,u.envelope,?_⟩
  intro D h v i _
  refine le_trans (combine l t e t₀ e₀ (fun _ => nonneg ..) (b v) ?_ i) r
  intro g a
  by_cases c : G.body g ⊆ D
  · obtain ⟨d,f,k⟩ := InsertionCost.probability u v c
    rw [k,exp_le_exp]
    linarith only [(abs_le.mp f).2,j v g c a]
  rw [Occupancy.off G D h c]
  exact (exp_pos _).le

end Thermal.FrequencyGain
