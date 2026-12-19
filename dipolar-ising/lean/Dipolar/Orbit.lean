module

public import Dipolar.LinePhase

/-!
# From equal return times to periodic spin sequences

A run starts just after a wall, so a phase with position zero is one
shift past the wall. Keeping this offset explicit lets us read off the
phase and the width from the wall locations of a one-sided sequence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.SpinEnergy Dipolar.WallShift Dipolar.LineSeries Dipolar.LineOptimum
open Dipolar.UniformRun Dipolar.LinePhase
namespace Dipolar.Orbit

variable {Ω : Type*} {T : Ω → Ω} {s : Ω → Bool} {x : Ω} {h : ℕ}

def regular (T : Ω → Ω) (s : Ω → Bool) (h : ℕ) (x : Ω) :=
  ∀ j : ℕ, returnTime T (wall T s) ((nextWall T (wall T s))^[j] x) = h

theorem first_return (p : 0 < h) (r : returnTime T (wall T s) x = h) :
    x ∈ returnPiece T (wall T s) (h-1) := by
  classical
  unfold returnTime at r
  split at r
  · rename_i ex
    rw [← r,Nat.add_sub_cancel]
    exact Nat.find_spec ex
  · omega

theorem wall_pattern (p : 0 < h) (r : regular T s h x) (n : ℕ) :
    T^[n] x ∈ wall T s ↔ h ∣ n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have head : returnTime T (wall T s) x = h := r 0
    have pcs := first_return p head
    by_cases lt : n < h
    · cases n with
      | zero => exact iff_of_true pcs.1 (dvd_zero _)
      | succ n =>
        exact iff_of_false (pcs.2.2 n (by omega))
          (fun d => lt.not_ge (Nat.le_of_dvd (Nat.succ_pos n) d))
    have tail : regular T s h (T^[h] x) := by
      have e : nextWall T (wall T s) x = T^[h] x := by rw [nextWall,head]
      rw [← e]
      intro j
      rw [← iterate_succ_apply]
      exact r (j+1)
    have e := ih (n-h) (by omega) tail
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega)] at e
    rw [e]
    constructor
    · intro d
      simpa [Nat.sub_add_cancel (show h ≤ n by omega)] using (dvd_add d (dvd_refl h))
    · exact fun d => Nat.dvd_sub d (dvd_refl _)

theorem same_trace {Λ : Type*} {U : Λ → Λ} {f : Λ → Bool} {y : Λ}
    (e : s x = f y) (w : ∀ n : ℕ, T^[n] x ∈ wall T s ↔ U^[n] y ∈ wall U f) (n : ℕ) :
    s (T^[n] x) = f (U^[n] y) := by
  induction n with
  | zero => exact e
  | succ n ih =>
    have a : s (T^[n] x) ≠ s (T (T^[n] x)) ↔ f (U^[n] y) ≠ f (U (U^[n] y)) := w n
    rw [ih] at a
    rw [iterate_succ_apply',iterate_succ_apply']
    cases h₀ : f (U^[n] y) <;> cases h₁ : s (T (T^[n] x)) <;>
      cases h₂ : f (U (U^[n] y)) <;> simp_all

theorem last_regular (p : 0 < h) (b : Bool) :
    regular (shift p) Prod.snd h (last p,b) := by
  let W := wall (shift p) Prod.snd
  have mem (n : ℕ) : (nextWall (shift p) W)^[n] (last p,b) ∈ W := by
    induction n with
    | zero => exact (walls p b).1
    | succ n ih =>
      rw [iterate_succ_apply']
      generalize (nextWall (shift p) W)^[n] (last p,b) = z at ih ⊢
      rcases z with ⟨k,c⟩
      have e : k = last p := (wall_iff p _).mp ih
      subst k
      rw [nextWall_on_piece (walls p c)]
      exact (walls p c).2.1
  exact fun n => length_wall p (mem n)

/-- All future spins, including the spin at the origin. -/
def phase (T : Ω → Ω) (s : Ω → Bool) (p : 0 < h) (y : Phase h) : Set Ω :=
  {x | ∀ n : ℕ, s (T^[n] x) = ((⇑(shift p))^[n] y).2}

theorem from_wall (p : 0 < h) (r : regular T s h x) :
    x ∈ phase T s p (last p,s x) :=
  same_trace rfl fun n => (wall_pattern p r n).trans (wall_pattern p (last_regular p _) n).symm

theorem advance {p : 0 < h} {y : Phase h} (a : x ∈ phase T s p y) (n : ℕ) :
    T^[n] x ∈ phase T s p ((⇑(shift p))^[n] y) := by
  intro k
  rw [← iterate_add_apply,← iterate_add_apply]
  exact a (k+n)

theorem phase_wall {p : 0 < h} {y : Phase h} (a : x ∈ phase T s p y) (n : ℕ) :
    T^[n] x ∈ wall T s ↔ h ∣ n+(y.1.val+1) := by
  have b := advance a n
  have e : T^[n] x ∈ wall T s ↔ (⇑(shift p))^[n] y ∈ wall (shift p) Prod.snd := by
    have u := b 0
    have v := b 1
    simp only [iterate_zero_apply,iterate_one] at u v
    simp only [wall,mem_ofPred_eq,u,v]
  rw [e,← wall_pattern p (last_regular p (!y.2)),iterate_add_apply,
    from_last p _ _ y.1.isLt,Bool.not_not]

variable {p : 0 < h} {y : Phase h}

theorem delay (a : x ∈ phase T s p y) :
    T^[h-(y.1.val+1)] x ∈ wall T s := by
  rw [phase_wall a,Nat.sub_add_cancel (by omega)]

theorem last_at_wall (a : x ∈ phase T s p y) (w : x ∈ wall T s) : y.1 = last p := by
  have dv := (phase_wall a 0).mp w
  rw [Nat.zero_add] at dv
  have le := Nat.le_of_dvd (Nat.succ_pos _) dv
  apply Fin.ext
  change y.1.val = h-1
  omega

theorem gap (a : x ∈ phase T s p y) (w : x ∈ wall T s) :
    x ∈ returnPiece T (wall T s) (h-1) := by
  have d : y.1.val + 1 = h := by
    rw [last_at_wall a w]
    change h-1+1 = h
    omega
  refine ⟨w,?_,?_⟩
  · rw [phase_wall a,d,Nat.sub_add_cancel p]
    exact dvd_add (dvd_refl _) (dvd_refl _)
  · intro k hk m
    have dv := (phase_wall a _).mp m
    rw [d] at dv
    have small := Nat.dvd_sub dv (dvd_refl h)
    rw [Nat.add_sub_cancel] at small
    have l := Nat.le_of_dvd (Nat.succ_pos _) small
    omega

theorem duration (a : x ∈ phase T s p y) (w : x ∈ wall T s) :
    returnTime T (wall T s) x = h := by
  rw [returnTime_on_piece (gap a w),Nat.sub_add_cancel p]

theorem forced (a : x ∈ phase T s p y) (w : x ∈ wall T s) : regular T s h x := by
  intro j
  induction j generalizing x y with
  | zero => exact duration a w
  | succ j ih =>
    rw [iterate_succ_apply,nextWall,duration a w]
    have ha := (gap a w).2.1
    rw [Nat.sub_add_cancel p] at ha
    exact ih (advance a h) ha

theorem width_unique {k : ℕ} {q : 0 < k} {z : Phase k}
    (a : x ∈ phase T s p y) (b : x ∈ phase T s q z) : h = k :=
  (duration (advance a _) (delay a)).symm.trans (duration (advance b _) (delay a))

theorem phase_unique {z : Phase h} (a : x ∈ phase T s p y) (b : x ∈ phase T s p z) :
    y = z := by
  have u := Nat.le_of_dvd (by omega : 0 < h - (y.1.val+1) + (z.1.val+1))
    ((phase_wall b _).mp (delay a))
  have v := Nat.le_of_dvd (by omega : 0 < h - (z.1.val+1) + (y.1.val+1))
    ((phase_wall a _).mp (delay b))
  exact Prod.ext (Fin.ext (by omega)) ((a 0).symm.trans (b 0))

end Dipolar.Orbit
