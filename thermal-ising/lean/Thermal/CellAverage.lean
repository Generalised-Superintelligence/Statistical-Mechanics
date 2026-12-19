module

public import Thermal.Patterns

/-!
# Exchange signal of a translated or rotated stripe

A period cell may straddle the coordinate axes. Reduce each displaced
site by Euclidean division and reindex the finite sum. Interchanging
the two axes permutes both the cell and the four unit bonds.
-/

@[expose] public section
noncomputable section
open Finset Thermal.Grid Thermal.SquareSignal Thermal.Periodic Thermal.Patterns
open Thermal.ExchangeBox Thermal.StripeSignal

namespace Thermal.CellAverage

variable {n h : ℕ} {f : Plane → ℝ} {q : State} {t : Bool}

def residue (p : 0 < n) (a : Plane) : Box 2 n := fun j =>
  ⟨(a j % n).toNat,by have := Int.emod_lt_of_pos (a j) (by omega : (0:ℤ) < n); omega⟩

theorem coordinate (p : 0 < n) (a : Plane) (j : Fin 2) :
    loc (residue p a) j = a j % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem reduce (p : 0 < n) (r : Repeats n f) (a : Plane) :
    f a = f (loc (residue p a)) := by
  have e : a = loc (residue p a) + n • (fun j => a j / n : Plane) := by
    funext j
    rw [Pi.add_apply,Pi.smul_apply,coordinate,nsmul_eq_mul]
    exact (Int.emod_add_mul_ediv ..).symm
  exact (congrArg f e).trans (r _ _)

theorem bijective (p : 0 < n) (a : Plane) :
    Function.Bijective (fun i : Box 2 n => residue p (loc i + a)) := by
  apply Finite.injective_iff_bijective.mp
  intro i k he
  funext j
  have e := congrArg (fun x : Box 2 n => loc x j) he
  simp only [coordinate,Pi.add_apply] at e
  have u : loc i j % n = loc k j % n :=
    Int.ModEq.add_right_cancel' (n := n) (a j) e
  have l (z : Box 2 n) : loc z j % n = loc z j :=
    Int.emod_eq_of_lt (by unfold loc; omega)
      (by unfold loc; exact_mod_cast (z j).isLt)
  rw [l,l] at u
  exact Fin.ext (Int.ofNat_inj.mp u)

theorem shift (p : 0 < n) (r : Repeats n f) (a : Plane) :
    average (fun i => f (i+a)) n = average f n := by
  unfold average
  congr 1
  exact sum_bijective _ (bijective p a) (fun _ => by simp) (fun _ _ => reduce p r _)

theorem signal_move (q : State) (a i : Plane) :
    signal (move q a) i = signal q (i+a) := by
  simp only [signal,Cuts.pair,Cuts.sign,move,sub_add_eq_add_sub]
  rfl

theorem signal_turn (v : Bool) (q : State) (i : Plane) :
    signal (fun j => q (turn v j)) i = signal q (turn v i) := by
  unfold signal steps
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have l : turn true east = north := rfl
  have r : turn true north = east := rfl
  cases v
  · rfl
  · simp only [Cuts.pair,Cuts.sign,map_sub,map_neg,l,r]
    ring

theorem turn_mean (v : Bool) (f : Plane → ℝ) (n : ℕ) :
    average (fun i => f (turn v i)) n = average f n := by
  cases v
  · rfl
  · let swap (x : Box 2 n) : Box 2 n := ![x 1,x 0]
    have w : Function.Involutive swap := by
      intro x
      funext j
      fin_cases j <;> rfl
    unfold average
    congr 1
    apply sum_bijective _ w.bijective (fun _ => by simp)
    intro x _
    exact congrArg f (show turn true (loc x) = loc (swap x) by funext j; fin_cases j <;> rfl)

theorem mean (p : 0 < h) (o : orbit h t q) (d : 2*h ∣ n) (pos : 0 < n) :
    average (signal q) n = value h t := by
  obtain ⟨v,a,rfl⟩ := o
  have u : orbit h t (oriented h t v) :=
    ⟨v,0,funext fun i => by rw [move,add_zero]⟩
  have e : signal (move (oriented h t v) a) =
      fun i => signal (oriented h t v) (i+a) := funext (signal_move _ _)
  rw [e,shift pos (repeats_signal (repeats p u d))]
  have b : signal (oriented h t v) = fun i => signal (stripe h t) (turn v i) :=
    funext fun i => signal_turn _ _ _
  rw [b,turn_mean]
  obtain ⟨m,rfl⟩ := d
  have k : 0 < m := Nat.pos_of_mul_pos_left pos
  rw [mul_comm (2*h),period_average (repeats_signal (repeats_stripe p t)) k,signal_mean p t]

end Thermal.CellAverage
