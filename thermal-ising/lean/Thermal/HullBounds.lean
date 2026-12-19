module

public import Thermal.HullResponse

/-!
# A one-site recursion for dilute hulls

We charge an object for the sites excluded by its fence. The input is
a bound on the expected charge of the object covering a prescribed
site. The soft interaction may have either sign. Only its absolute
sum per site enters.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.FreezeHull
open Thermal.Occupancy Thermal.HullResponse

namespace Thermal.HullBounds

variable {I Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq I]

def size (G : Model I Γ) (g : Γ) := ((G.fence g).card:ℝ)

structure Dilute (G : Model I Γ) (valid : Finset I → (Γ → ℝ) → Prop) (η B : ℝ) : Prop where
  rare : 0 ≤ η
  cost : 0 ≤ B
  small : (2+3*B)*η ≤ 1
  restrict : ∀ {D h E}, valid D h → E ⊆ D → valid E h
  freeze : ∀ {D h}, valid D h → ∀ g, G.body g ⊆ D → ∀ t ∈ Set.Ioo (0:ℝ) 1,
    valid (D \ G.fence g) (shift h (G.link g) t)
  envelope : ∀ {D h}, valid D h → ∀ g, G.body g ⊆ D → ∃ c : I → ℝ,
    (∀ i, 0 ≤ c i) ∧ dominated G (D \ G.fence g) (G.link g) c ∧
      ∑ i ∈ D \ G.fence g, c i ≤ B * size G g
  frequency : ∀ {D h}, valid D h → ∀ i ∈ D,
    ∑ g ∈ choices G D i, chance G D h g * size G g ≤ η

def stable (G : Model I Γ) (z : Γ → ℝ) (η : ℝ) (D : Finset I) (h : Γ → ℝ) :=
  (∀ i ∈ D, |avg G D h z - avg G (D.erase i) h z| ≤ 2*η) ∧
  (∀ i ∈ D, ∑ g ∈ choices G D i,
    chance G D h g * |pinned G D h z g - avg G D h z| ≤ 3*η)

variable {G : Model I Γ} {D : Finset I} {h z : Γ → ℝ}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}

omit [Fintype Γ] [DecidableEq Γ] [DecidableEq I] in
theorem one (G : Model I Γ) (g : Γ) : 1 ≤ size G g := by
  have e : (G.fence g).Nonempty := (G.live g).mono (G.inside g)
  unfold size
  exact_mod_cast card_pos.mpr e

theorem small (u : Dilute G valid η B) : 2 * η ≤ 1 := by
  linarith only [u.small,mul_nonneg u.cost u.rare]

theorem delete (u : Dilute G valid η B)
    (ih : ∀ U ⊆ D, stable G z η U h) (A : Finset I) :
    |avg G D h z - avg G (D \ A) h z| ≤ A.card * (2*η) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A b prev =>
    have e : D \ insert i A = (D \ A).erase i := by ext; simp; tauto
    rw [e,card_insert_of_notMem b,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_sub_le _ (avg G (D \ A) h z) _).trans (add_le_add prev ?_)
    by_cases a : i ∈ D \ A
    · exact (ih _ sdiff_subset).1 i a
    · rw [erase_eq_of_notMem a,sub_self,abs_zero]
      exact mul_nonneg (by norm_num) u.rare

theorem vary (u : Dilute G valid η B) (w : valid D h) {g : Γ} (b : G.body g ⊆ D)
    (ih : ∀ k, valid (D \ G.fence g) k → stable G z η (D \ G.fence g) k) :
    |avg G (D \ G.fence g) (frozen G h g) z - avg G (D \ G.fence g) h z| ≤
      3*η * (B * size G g) := by
  obtain ⟨c,v,d,e⟩ := u.envelope w g b
  obtain ⟨t,ht,r⟩ := between G (D \ G.fence g) h (G.link g) z
  rw [show frozen G h g = (fun k => h k + G.link g k) from rfl,r]
  exact (bound _ _ d v (ih _ (u.freeze w g b t ht)).2).trans
    (mul_le_mul_of_nonneg_left e (mul_nonneg (by norm_num) u.rare))

end Thermal.HullBounds
