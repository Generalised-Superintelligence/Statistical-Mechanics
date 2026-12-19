module

public import Thermal.StripeSignal

/-!
# Local agreement with periodic reference patterns

The tests allow both orientations and arbitrary translates. At a
crossing, a window is bad only if neither of the two widths fits it.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Cuts Thermal.Specification Thermal.SquareSignal
open Thermal.Periodic Thermal.StripeSignal

namespace Thermal.Patterns

def turn (v : Bool) : Plane ≃+ Plane where
  toFun i := if v then ![i 1,i 0] else i
  invFun i := if v then ![i 1,i 0] else i
  left_inv i := by cases v <;> funext j <;> fin_cases j <;> rfl
  right_inv i := by cases v <;> funext j <;> fin_cases j <;> rfl
  map_add' _ _ := by cases v <;> funext j <;> fin_cases j <;> rfl

def oriented (h : ℕ) (t v : Bool) : State := fun i => stripe h t (turn v i)
def move (q : State) (a : Plane) : State := fun i => q (i+a)

def orbit (h : ℕ) (t : Bool) (q : State) :=
  ∃ v a, q = move (oriented h t v) a

def both (h : ℕ) (t : Bool) (q : State) := orbit h t q ∨ orbit (h+1) t q

def defects (P : State → Prop) (S : Finset Plane) (y : State) :=
  {i : Plane | ∀ q, P q → ∃ a ∈ S, y (a+i) ≠ q a}

def Stability (J : ℝ) (P : State → Prop) : Prop :=
  ∀ S : Finset Plane, ∃ κ : ℝ, 0 < κ ∧ ∀ q, P q → ∀ A : Finset Plane, ∀ y : State,
    (∀ j ∉ A, y j = q j) → (defects P S y).Finite ∧
    κ * ((defects P S y).ncard : ℝ) ≤ energy (dipolar J) A y - energy (dipolar J) A q

variable {t : Bool} {h n : ℕ} {q : State}

theorem reference (h : ℕ) (t : Bool) : orbit h t (stripe h t) := by
  exact ⟨false,0,funext fun i => by rw [move,add_zero]; rfl⟩

theorem translates (o : orbit h t q) (a : Plane) : orbit h t (move q a) := by
  obtain ⟨v,b,rfl⟩ := o
  exact ⟨v,a+b,funext fun i => by simp [move,add_assoc]⟩

theorem closed (o : both h t q) (a : Plane) : both h t (move q a) :=
  o.imp (fun w => translates w a) (fun w => translates w a)

theorem repeats (p : 0 < h) (o : orbit h t q) (d : 2*h ∣ n) : Repeats n q := by
  obtain ⟨v,a,rfl⟩ := o
  obtain ⟨m,rfl⟩ := d
  intro i b
  simp only [move,oriented,add_right_comm i _ a,map_add,map_nsmul,mul_smul (2*h) m]
  rw [repeats_stripe p t]

theorem opposite (p : 0 < h) (o : orbit h t q) :
    ∃ e : Plane, ∀ i, sign q (i + h • e) = -sign q i := by
  obtain ⟨v,a,rfl⟩ := o
  refine ⟨(turn v).symm east,fun i => ?_⟩
  simp only [sign,move,oriented,stripe,add_right_comm i _ a,map_add,map_nsmul,
    AddEquiv.apply_symm_apply,decide_eq_true_eq]
  rw [phase_shift p t]
  have e : east 0 = 1 := rfl
  have f : east 1 = 0 := rfl
  simp only [e,f,mul_zero,ite_self,add_zero]
  split_ifs <;> norm_num <;> omega

def period (h : ℕ) := 2*h*(h+1)

theorem period_pos (p : 0 < h) : 0 < period h := by unfold period; positivity

theorem common (p : 0 < h) (o : both h t q) : Repeats (period h) q := by
  rcases o with w|w
  · exact repeats p w (dvd_mul_right _ _)
  · exact repeats (Nat.succ_pos h) w ⟨h,by unfold period; rw [Nat.succ_eq_add_one]; ring⟩

end Thermal.Patterns
