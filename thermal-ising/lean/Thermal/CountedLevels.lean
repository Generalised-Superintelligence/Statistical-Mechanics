module

public import Thermal.FrequencyGain

/-!
# Finitely many levels with a uniform remainder

A single cutoff controls the whole list. Only the sum of the
activities enters the estimate, so that equal contributions
can cancel before rescaling by a higher energy.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.Occupancy
open Thermal.ShapeSum Thermal.FillingCode Thermal.ShapeTail Thermal.VacancyScan
open Thermal.ActivityWindow Thermal.FirstLevel
open scoped Classical
namespace Thermal.CountedLevels

variable {I Γ Λ : Type*} [Fintype Γ] [DecidableEq I] [DecidableEq Λ]
variable {G : Model I Γ} {D : Finset I} {s : Γ → Λ} {n : Λ → ℕ}
variable {K τ L α x y : ℝ} {m : ℕ} {a : Γ → ℝ} {S : Finset Γ}
variable [DecidableEq Γ] {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}

def activity (S : Finset Γ) (a : Γ → ℝ) := ∑ g ∈ S, exp (a g)

structure ListAt (G : Model I Γ) (D : Finset I) (s : Γ → Λ) (n : Λ → ℕ)
    (m : ℕ) (a : Γ → ℝ) (S : Finset Γ) (y : ℝ) : Prop where
  inside : ∀ g ∈ S, G.body g ⊆ D ∧ short s n m g
  gap : ∀ g, G.body g ⊆ D → short s n m g → g ∉ S → a g ≤ y

omit [DecidableEq Γ] in
theorem bounds (l : Layout G s n K) (t : 0 ≤ α) (e : ratio K α < 1)
    (d : ListAt G D s n m a S y) :
    activity S a ≤ singles G D (weight s n m a) ∧
    singles G D (weight s n m a) ≤ activity S a + D.card * (exp y * multiplicity m K α) := by
  let T := univ.filter (fun g => G.body g ⊆ D)
  let p (g : Γ) := if G.body g ⊆ D ∧ g ∉ S then weight s n m a g else 0
  have h (g : Γ) : 0 ≤ p g := by unfold p weight; split_ifs <;> positivity
  have j : S ⊆ T := fun g b => mem_filter.mpr ⟨mem_univ _,(d.inside g b).1⟩
  have b : singles G D (weight s n m a) = activity S a + singles G D p := by
    have k (g : Γ) (v : g ∈ T) : weight s n m a g = (if g ∈ S then exp (a g) else 0) + p g := by
      by_cases r : g ∈ S
      · simp [p,weight,r,(d.inside g r).2]
      simp [p,r,(mem_filter.mp v).2]
    change (∑ g ∈ T, _) = _
    rw [sum_congr rfl k,sum_add_distrib,← sum_filter,show T.filter (fun g => g ∈ S) = S by
      ext; exact mem_filter.trans ⟨And.right,fun b => ⟨j b,b⟩⟩]
    rfl
  rw [b]
  refine ⟨le_add_of_nonneg_right (sum_nonneg (fun g _ => h g)),
    add_le_add le_rfl (distribute G D p h ?_)⟩
  intro i
  refine small_count l t e (m := m) (exp_pos y).le (fun g => ?_) i
  by_cases z : G.body g ⊆ D ∧ g ∉ S
  · by_cases k : short s n m g
    · simpa [p,z,weight,k] using exp_le_exp.mpr (d.gap g z.1 k z.2)
    simp [p,z,weight,k]
  simp only [p,z,↓reduceIte]
  split <;> positivity

theorem estimate (u : Dilute G valid η B) (l : Layout G s n K)
    (w : valid D 0) (r : 0 ≤ L) (v : ∀ g, |G.cost g - a g| ≤ L*size G g)
    (t : 0 ≤ τ) (e : ratio K (τ/2) < 1)
    (b : ∀ E ⊆ D, rare s n τ (chance G E 0))
    (t₀ : 0 ≤ α) (e₀ : ratio K α < 1) (f : ListAt G D s n m a S y) :
    let d := slack m η B L
    exp (-d) * activity S a ≤ log (Z G D 0) ∧
    log (Z G D 0) ≤ exp d * activity S a + D.card * error m K α τ y d := by
  obtain ⟨p,q⟩ := pressure u l w r v t e b m
  obtain ⟨i,j⟩ := bounds l t₀ e₀ f
  let d := slack m η B L
  have h : 0 ≤ width m η B L := by
    have k := u.cost
    have z := u.rare
    unfold width
    positivity
  have z : 0 ≤ activity S a := sum_nonneg fun _ _ => (exp_pos _).le
  have a : width m η B L ≤ d := le_add_of_nonneg_left (by exact mul_nonneg (by norm_num) u.rare)
  have c : exp (2*η) ≤ exp d := exp_le_exp.mpr (le_add_of_nonneg_right h)
  refine ⟨le_trans (mul_le_mul (exp_le_exp.mpr (neg_le_neg a)) i z (exp_pos _).le) p,
    q.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left j (exp_pos _).le) le_rfl) (exp_pos _).le).trans ?_)⟩
  have y₀ := mul_le_mul_of_nonneg_right c (mul_nonneg (Nat.cast_nonneg (α := ℝ) D.card)
    (mul_nonneg (exp_pos (-(m*(τ/2)))).le (nonnegative l.base e)))
  unfold error
  rw [show exp (slack m η B L) = exp (2*η)*exp (width m η B L) from exp_add ..]
  unfold d slack at y₀
  rw [exp_add] at y₀
  linarith only [y₀]

end Thermal.CountedLevels
