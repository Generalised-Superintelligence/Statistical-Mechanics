module

public import Thermal.ShapeTail

/-!
# Resolving a low-energy window at fixed temperature

The score at the reference exchange is a function of a single hull.
We allow a perturbation proportional to its area. Contours with fewer
than m support indices are counted with their exact reference score.
All larger contours share a uniform error per site.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.Occupancy
open Thermal.ShapeSum Thermal.FillingCode Thermal.ShapeTail Thermal.VacancyScan
namespace Thermal.ActivityWindow

variable {I Γ : Type*} [Fintype Γ] [DecidableEq I] [DecidableEq Γ]
variable {G : Model I Γ} {D : Finset I} {h : Γ → ℝ}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}
variable {Λ : Type*} [DecidableEq Λ] {s : Γ → Λ} {n : Λ → ℕ} {K τ L : ℝ}
variable {m : ℕ} {a : Γ → ℝ}

def weight (s : Γ → Λ) (n : Λ → ℕ) (m : ℕ) (a : Γ → ℝ) (g : Γ) :=
  if short s n m g then exp (a g) else 0

def width (m : ℕ) (η B L : ℝ) := ((2+B)*η+L) * 64^m

variable (u : Dilute G valid η B) (l : Layout G s n K) (w : valid D 0)
  (r : 0 ≤ L) (v : ∀ g, |G.cost g - a g| ≤ L*size G g)

include u l r v in
theorem hull (w : valid D 0) {g : Γ} (b : G.body g ⊆ D) (m : ℕ) :
    exp (-width m η B L)*weight s n m a g ≤ chance G D 0 g ∧
    chance G D 0 g ≤ exp (width m η B L)*weight s n m a g +
      rest s n m (chance G D 0) g := by
  by_cases h : short s n m g
  · obtain ⟨x,y,t⟩ := InsertionCost.probability u w b
    rw [Pi.zero_apply,add_zero] at y
    have f := (fence l g).trans (pow_le_pow_right₀ (by norm_num) (show n (s g)+1 ≤ m from h))
    have d : |x-a g| ≤ width m η B L := by
      refine (abs_sub_le _ (G.cost g) _).trans ((add_le_add y (v g)).trans ?_)
      rw [← add_mul,width]
      exact mul_le_mul_of_nonneg_left f
        (add_nonneg (mul_nonneg (add_nonneg (by norm_num) u.cost) u.rare) r)
    simp only [weight,rest,h,↓reduceIte,add_zero,t,← exp_add,exp_le_exp]
    rw [abs_le] at d
    constructor <;> linarith only [d]
  simp only [weight,rest,h,↓reduceIte,mul_zero,zero_add]
  exact ⟨nonneg ..,le_rfl⟩

include u l w r v in
theorem pressure (t : 0 ≤ τ) (e : ratio K (τ/2) < 1)
    (b : ∀ E ⊆ D, rare s n τ (chance G E 0)) (m : ℕ) :
    let z := singles G D (weight s n m a)
    exp (-width m η B L) * z ≤ log (Z G D 0) ∧
    log (Z G D 0) ≤ exp (2*η) * (exp (width m η B L)*z +
      D.card * (exp (-(m*(τ/2))) * budget K (τ/2))) := by
  dsimp only
  have k (E : Finset I) (y : E ⊆ D) (i : I) (g : Γ) (h : g ∈ choices G E i) :=
    hull u l r v (u.restrict w y) ((allowed ..).mp h).1 m
  have z := scan u w (l := fun g => exp (-width m η B L)*weight s n m a g)
    (r := fun g => exp (width m η B L)*weight s n m a g)
    (ε := exp (-(m*(τ/2))) * budget K (τ/2))
    (fun E y i _ => sum_le_sum fun g h => (k E y i g h).1) (by
      intro E y i _
      refine (sum_le_sum fun g h => (k E y i g h).2).trans ?_
      rw [sum_add_distrib]
      refine add_le_add le_rfl (le_trans ?_ (tail l t e (fun _ => nonneg ..) (b E y) m i))
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun g h => mem_filter.mpr ⟨mem_univ _,((allowed ..).mp h).2⟩
      intro g _ _
      unfold rest
      split
      · exact le_rfl
      exact nonneg ..)
  simpa only [singles,← mul_sum] using z

end Thermal.ActivityWindow
