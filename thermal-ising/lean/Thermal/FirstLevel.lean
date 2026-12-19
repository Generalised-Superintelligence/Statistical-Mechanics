module

public import Thermal.ActivityWindow

/-!
# First energy level and the error from the remaining shapes

The per-site error has two terms. The first uses the gap above the
specified level. The second uses only a uniform contour estimate.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.Occupancy
open Thermal.ShapeSum Thermal.FillingCode Thermal.ShapeTail Thermal.VacancyScan
open Thermal.ActivityWindow
namespace Thermal.FirstLevel

variable {I Γ Λ : Type*} [Fintype Γ] [DecidableEq I] [DecidableEq Λ]
variable {G : Model I Γ} {D : Finset I} {s : Γ → Λ} {n : Λ → ℕ}
variable {K τ L α x y : ℝ} {m : ℕ} {a : Γ → ℝ} {S : Finset Γ}

def multiplicity (m : ℕ) (K α : ℝ) := exp ((α+1)*64^m) * budget K α

structure ListAt (G : Model I Γ) (D : Finset I) (s : Γ → Λ) (n : Λ → ℕ)
    (m : ℕ) (a : Γ → ℝ) (S : Finset Γ) (x y : ℝ) : Prop where
  exact : ∀ g ∈ S, G.body g ⊆ D ∧ short s n m g ∧ a g = x
  gap : ∀ g, G.body g ⊆ D → short s n m g → g ∉ S → a g ≤ y

omit [DecidableEq Λ] in
theorem distribute (G : Model I Γ) (D : Finset I) (p : Γ → ℝ) (b : ∀ g, 0 ≤ p g)
    {C : ℝ} (v : ∀ i, ∑ g ∈ hit G i, p g ≤ C) :
    singles G D p ≤ D.card * C := by
  let T := univ.filter (fun g => G.body g ⊆ D)
  have e : ∑ i ∈ D, ∑ g ∈ T, (if i ∈ G.body g then p g else 0) ≤ D.card * C := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i _ => le_trans ?_ (v i)
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _)) (fun g _ _ => b g)
  rw [sum_comm] at e
  refine le_trans ?_ e
  refine sum_le_sum fun g h => ?_
  have k : D.filter (fun i => i ∈ G.body g) = G.body g := by
    ext; exact mem_filter.trans ⟨And.right,fun v => ⟨(mem_filter.mp h).2 v,v⟩⟩
  rw [← sum_filter,k,sum_const,nsmul_eq_mul]
  exact le_mul_of_one_le_left (b g) (by exact_mod_cast card_pos.mpr (G.live g))

theorem bounds (l : Layout G s n K) (t : 0 ≤ α) (e : ratio K α < 1)
    (d : ListAt G D s n m a S x y) :
    S.card * exp x ≤ singles G D (weight s n m a) ∧
    singles G D (weight s n m a) ≤ S.card * exp x + D.card * (exp y * multiplicity m K α) := by
  classical
  let T := univ.filter (fun g => G.body g ⊆ D)
  let p (g : Γ) := if G.body g ⊆ D ∧ g ∉ S then weight s n m a g else 0
  have h (g : Γ) : 0 ≤ p g := by unfold p weight; split_ifs <;> positivity
  have j : S ⊆ T := fun g b => mem_filter.mpr ⟨mem_univ _,(d.exact g b).1⟩
  have b : singles G D (weight s n m a) = S.card * exp x + singles G D p := by
    have k (g : Γ) (v : g ∈ T) : weight s n m a g = (if g ∈ S then exp x else 0) + p g := by
      by_cases r : g ∈ S
      · obtain ⟨_,i,z⟩ := d.exact g r
        simp [p,weight,r,i,z]
      simp [p,r,(mem_filter.mp v).2]
    change (∑ g ∈ T, _) = _
    rw [sum_congr rfl k,sum_add_distrib,← sum_filter,show T.filter (fun g => g ∈ S) = S by
      ext; exact mem_filter.trans ⟨And.right,fun b => ⟨j b,b⟩⟩,sum_const,nsmul_eq_mul]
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

variable [DecidableEq Γ] {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}

def slack (m : ℕ) (η B L : ℝ) := 2*η + width m η B L

def error (m : ℕ) (K α τ y d : ℝ) :=
  exp d * (exp y * multiplicity m K α + exp (-(m*(τ/2))) * budget K (τ/2))

/-- A finite, volume-uniform first-activity expansion. -/
theorem estimate (u : Dilute G valid η B) (l : Layout G s n K)
    (w : valid D 0) (r : 0 ≤ L) (v : ∀ g, |G.cost g - a g| ≤ L*size G g)
    (t : 0 ≤ τ) (e : ratio K (τ/2) < 1)
    (b : ∀ E ⊆ D, rare s n τ (chance G E 0))
    (t₀ : 0 ≤ α) (e₀ : ratio K α < 1) (f : ListAt G D s n m a S x y) :
    let d := slack m η B L
    S.card * exp (x-d) ≤ log (Z G D 0) ∧
    log (Z G D 0) ≤ S.card * exp (x+d) + D.card * error m K α τ y d := by
  obtain ⟨p,q⟩ := pressure u l w r v t e b m
  obtain ⟨i,j⟩ := bounds l t₀ e₀ f
  let d := slack m η B L
  have h : 0 ≤ width m η B L := by
    have k := u.cost
    have z := u.rare
    unfold width
    positivity
  have a : width m η B L ≤ d := le_add_of_nonneg_left (by exact mul_nonneg (by norm_num) u.rare)
  have c : exp (2*η) ≤ exp d := exp_le_exp.mpr (le_add_of_nonneg_right h)
  refine ⟨le_trans ?_ ((mul_le_mul_of_nonneg_left i (exp_pos _).le).trans p),
    q.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left j (exp_pos _).le) le_rfl) (exp_pos _).le).trans ?_)⟩
  · rw [show exp _ * (S.card * exp x) = S.card * exp (x-width m η B L) by
      rw [sub_eq_add_neg,exp_add]; ring]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_left a x)) (Nat.cast_nonneg _)
  have y₀ := mul_le_mul_of_nonneg_right c (mul_nonneg (Nat.cast_nonneg (α := ℝ) D.card)
    (mul_nonneg (exp_pos (-(m*(τ/2)))).le (nonnegative l.base e)))
  unfold error
  rw [exp_add x,show exp (slack m η B L) = exp (2*η)*exp (width m η B L) from exp_add ..]
  unfold d slack at y₀
  rw [exp_add] at y₀
  linarith only [y₀]

end Thermal.FirstLevel
