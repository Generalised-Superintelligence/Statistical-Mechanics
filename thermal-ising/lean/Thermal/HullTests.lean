module

public import Thermal.Influence
public import Thermal.SourceCost

/-!
# Bounded site readings on decorated hulls

A reading at a site is zero unless that site is occupied. Combining
signed readings lets one control all site discrepancies by a single
application of the deletion inequality.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds Thermal.HullResponse
namespace Thermal.HullTests

variable {I Γ : Type*} [DecidableEq I] {G : Model I Γ} {Y : I → Γ → ℝ}

def localTest (G : Model I Γ) (Y : I → Γ → ℝ) :=
  ∀ i g, |Y i g| ≤ if i ∈ G.body g then 1 else 0

def combine (S : Finset I) (a : I → ℝ) (Y : I → Γ → ℝ) (g : Γ) :=
  ∑ i ∈ S, a i * Y i g

def direction (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem signed (x : ℝ) : direction x * x = |x| := by
  unfold direction
  split
  next h => simp [abs_of_nonneg h]
  next h => simp [abs_of_neg (lt_of_not_ge h)]

theorem unit (x : ℝ) : |direction x| ≤ 1 := by
  unfold direction
  split <;> simp

theorem support (u : localTest G Y) (S : Finset I) {a : I → ℝ} (v : ∀ i, |a i| ≤ 1)
    (g : Γ) : |combine S a Y g| ≤ size G g := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have m (i : I) : |a i * Y i g| ≤ if i ∈ G.body g then 1 else 0 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (v i)).trans (u i g)
  refine (sum_le_sum (s := S) fun i _ => m i).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold size
  exact_mod_cast card_le_card (show S.filter (fun i => i ∈ G.body g) ⊆ G.fence g from
    fun i e => G.inside g (mem_filter.mp e).2)

theorem point (u : localTest G Y) (D : Finset I) (i : I) :
    dominated G D (Y i) (fun j => if j = i then 1 else 0) := by
  intro g _
  simpa using u i g

variable [Fintype Γ]

omit [DecidableEq I] [Fintype Γ] in
theorem value (A : Finset Γ) (S : Finset I) (a : I → ℝ) (Y : I → Γ → ℝ) :
    total (combine S a Y) A = ∑ i ∈ S, a i * total (Y i) A := by
  simp only [total,combine,mul_sum]
  rw [sum_comm]

omit [DecidableEq I] in
theorem expected (G : Model I Γ) (D : Finset I) (h : Γ → ℝ)
    (S : Finset I) (a : I → ℝ) (Y : I → Γ → ℝ) :
    avg G D h (combine S a Y) = ∑ i ∈ S, a i * avg G D h (Y i) := by
  simp only [avg,HullGas.expect,value,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun A _ => mul_left_comm ..

variable [DecidableEq Γ] {D : Finset I} {h : Γ → ℝ}
variable {valid : Finset I → (Γ → ℝ) → Prop} {η B : ℝ}

theorem deletion (u : Dilute G valid η B) (w : valid D h)
    (t : localTest G Y) (S A : Finset I) :
    ∑ i ∈ S, |avg G D h (Y i) - avg G (D \ A) h (Y i)| ≤ A.card * (2*η) := by
  let a := fun i => direction (avg G D h (Y i) - avg G (D \ A) h (Y i))
  have e := Influence.remove u w (support t S (a := a) (fun _ => unit _)) A
  rw [expected,expected,← sum_sub_distrib] at e
  apply le_trans _ e
  apply le_trans _ (le_abs_self _)
  exact le_of_eq (sum_congr rfl fun i _ => by rw [← mul_sub]; exact (signed _).symm)

theorem difference (u : Dilute G valid η B) {E : Finset I} (w : valid D h) (v : valid E h)
    (t : localTest G Y) (S : Finset I) :
    ∑ i ∈ S, |avg G D h (Y i) - avg G E h (Y i)| ≤
      (((D \ E).card:ℝ)+(E \ D).card) * (2*η) := by
  have s := deletion u w t S (D \ E)
  have r := deletion u v t S (E \ D)
  have b : D \ (D \ E) = E \ (E \ D) := by ext; simp; tauto
  rw [b] at s
  rw [add_mul]
  refine le_trans ?_ (add_le_add s r)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [abs_sub_comm (avg G E h (Y i))]; exact abs_sub_le ..

end Thermal.HullTests
