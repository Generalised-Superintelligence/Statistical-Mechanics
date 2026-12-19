module

public import Thermal.HullSupport
public import Thermal.CountedLevels

/-!
# Accuracy of isolated-body probabilities with a size weight
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.FreezeHull
open Thermal.HullBounds Thermal.Occupancy
open Thermal.ShapeSum Thermal.FillingCode Thermal.ShapeTail Thermal.VacancyScan
open Thermal.ActivityWindow Thermal.FirstLevel
namespace Thermal.WeightedLevels

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]
variable {G H : Model I Γ} {D : Finset I} {h z : Γ → ℝ}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}
variable {Λ : Type*} [DecidableEq Λ] {s : Γ → Λ} {n : Λ → ℕ}
variable {K τ L α x y d : ℝ} {m : ℕ} {a : Γ → ℝ} {S : Finset Γ}

def atom (S : Finset Γ) (a : Γ → ℝ) (g : Γ) := if g ∈ S then exp (a g) else 0

def loss (m : ℕ) (K α : ℝ) := 3 * 64^m * multiplicity m K α + 1

theorem isolated {R : ℝ} (u : Dilute G valid η B) (l : Layout G s n K) (w : valid D 0)
    (r : 0 ≤ L) (v : ∀ g, |G.cost g - a g| ≤ L*size G g)
    (f : ∀ g, a g ≤ x) (k : CountedLevels.ListAt G D s n m a S y)
    (t : width m η B L ≤ 1) (b : width m η B L * exp x ≤ R) (e : exp y ≤ R)
    (g : Γ) (p : G.body g ⊆ D) (z : short s n m g) :
    |chance G D 0 g - atom S a g| ≤ 3*R := by
  let d := width m η B L
  have o : 0 ≤ d := by
    have c := u.cost
    have j := u.rare
    unfold d width
    positivity
  obtain ⟨i,j⟩ := ActivityWindow.hull u l r v w p m
  simp only [ActivityWindow.weight, rest, z, ↓reduceIte, add_zero] at i j
  have t₁ := abs_le.mp (abs_exp_sub_one_le (x := d) (by rwa [abs_of_nonneg o]))
  rw [abs_of_nonneg o] at t₁
  unfold atom
  split
  next q =>
    have c := mul_le_mul_of_nonneg_right (add_one_le_exp (-d)) (exp_pos (a g)).le
    have h := mul_le_mul_of_nonneg_right t₁.2 (exp_pos (a g)).le
    have a₁ := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (f g)) o).trans b
    change exp (-d) * exp (a g) ≤ _ at i
    change _ ≤ exp d * exp (a g) at j
    rw [abs_le]
    constructor <;> linarith only [c,h,a₁,i,j,e,exp_pos y]
  next q =>
    rw [sub_zero, abs_of_nonneg (nonneg ..)]
    exact j.trans (mul_le_mul (by change exp d ≤ 3; change d ≤ 1 at t; linarith only [t,t₁.2])
      ((exp_le_exp.mpr (k.gap g p z q)).trans e) (exp_pos _).le (by norm_num))

theorem weighted {R : ℝ} (l : Layout G s n K) (t : 0 ≤ τ) (e : ratio K (τ/2) < 1)
    (t₀ : 0 ≤ α) (e₀ : ratio K α < 1)
    (b : rare s n τ (chance G D 0)) (k : CountedLevels.ListAt G D s n m a S y)
    (j : ∀ g, G.body g ⊆ D → short s n m g → |chance G D 0 g - atom S a g| ≤ 3*R)
    (u : 0 ≤ R) (r : exp (-(m*(τ/2))) * budget K (τ/2) ≤ R) :
    ∑ g, |chance G D 0 g - atom S a g| * size G g ≤ D.card * (loss m K α * R) := by
  let p (g : Γ) := |chance G D 0 g - atom S a g| * size G g
  let q (g : Γ) := if G.body g ⊆ D ∧ short s n m g then p g else 0
  have f (g : Γ) : 0 ≤ p g :=
    mul_nonneg (abs_nonneg _) (zero_le_one.trans (HullBounds.one G g))
  have o (g : Γ) (h : ¬G.body g ⊆ D) : p g = 0 := by
    have a₁ : g ∉ S := fun v => h (k.inside g v).1
    simp [p, atom, a₁, Occupancy.off G D 0 h]
  have v (g : Γ) : q g ≤ if short s n m g then 3*R * 64^m else 0 := by
    unfold q
    split
    next h =>
      rw [ite_eq_left h.2]
      exact mul_le_mul (j g h.1 h.2)
        ((fence l g).trans (pow_le_pow_right₀ (by norm_num) (show n (s g)+1 ≤ m from h.2)))
        (zero_le_one.trans (HullBounds.one G g)) (by positivity)
    split <;> positivity
  have h (g : Γ) : p g = q g + rest s n m (chance G D 0) g * size G g := by
    by_cases w : G.body g ⊆ D
    · by_cases d : short s n m g
      · simp [q, w, d, rest]
      have a₁ : g ∉ S := fun i => d (k.inside g i).2
      simp [q, p, atom, d, a₁, rest, abs_of_nonneg (nonneg ..)]
    simp [q, w, o g w, rest, Occupancy.off G D 0 w]
  have i (a : I) : ∑ g ∈ hit G a, p g ≤ loss m K α * R := by
    simp_rw [h, sum_add_distrib]
    refine (add_le_add (small_count l t₀ e₀ (by positivity) v a)
      ((FrequencyGain.tail_size l t e (fun _ => nonneg ..) b m a).trans r)).trans_eq ?_
    unfold loss FirstLevel.multiplicity
    ring
  refine le_trans ?_ (FirstLevel.distribute G D p f i)
  exact le_of_eq (sum_subset (subset_univ _) (fun g _ d => o g (fun w =>
    d (mem_filter.mpr ⟨mem_univ _, w⟩)))).symm

omit [DecidableEq Λ] [DecidableEq I] in
/-- Compare to the reflected single-body sum. Reflection uses a
backward secant to bound a forward variation, including negative
steps. This avoids differentiating the perimeter discrepancy. -/
theorem reflect {z : Γ → ℝ} {C R : ℝ}
    (b : ∀ g, |z g| ≤ C * size G g) (t : 0 ≤ C)
    (p : ∑ g, |chance G D 0 g - atom S a g| * size G g ≤ D.card * R) :
    CountedLevels.activity S a - CountedLevels.activity S (fun g => a g - z g) -
      D.card * (C*R) ≤ ∑ g, z g * chance G D 0 g := by
  have e : CountedLevels.activity S a - CountedLevels.activity S (fun g => a g - z g) ≤
      ∑ g, z g * atom S a g := by
    simp only [CountedLevels.activity, atom, mul_ite, mul_zero, ← sum_filter, ← sum_sub_distrib]
    rw [show univ.filter (fun g => g ∈ S) = S by ext; simp]
    refine sum_le_sum fun g _ => ?_
    rw [sub_eq_add_neg (a g), exp_add]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-(z g))) (exp_pos (a g)).le]
  refine le_trans (sub_le_sub e le_rfl) ?_
  rw [sub_le_comm, ← sum_sub_distrib, mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p t)
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_sub_comm, mul_comm |chance G D 0 g - atom S a g|, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b g) (abs_nonneg _)

end Thermal.WeightedLevels
