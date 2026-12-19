module

public import Dipolar.StripEnumeration

/-!
# What the finite search proves

A lower entry is used only on a word whose final column is
nonzero. Induction on the actual remaining word rules out any
dependence on an assumed upper bound on its length.
-/

@[expose] public section
open Dipolar.StripeStencil
open Dipolar.StripWord Dipolar.StripDistance
open Dipolar.StripEnumeration
namespace Dipolar.StripSound

def ends (b : ℕ) : List ℕ → Prop
  | [] => b ≠ 0
  | c :: t => ends c t

def bounded (t : List ℕ) := ∀ c ∈ t, c < 16

theorem bound {v a b : ℕ} (hv : v < 3) (ha : a < 16) (hb : b < 16)
    {t : List ℕ} (l : bounded t) (e : ends b t) (p q : Bool) :
    distance v a b ≤ bill p q v a b t := by
  induction t generalizing v a b with
  | nil =>
    have z := checked (checked (verified v hv) ha) hb
    change b ≠ 0 at e
    simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,e,false_or,decide_eq_true_eq] at z
    rw [bill]
    exact z.1.trans (Nat.add_le_add (cheaper ..) (cheaper ..))
  | cons c t ih =>
    have z := checked (checked (verified v hv) ha) hb
    have hc : c < 16 := l _ (by simp)
    simp only [valid,Bool.and_eq_true] at z
    have y := of_decide_eq_true (checked z.2 hc)
    have r := ih (next_bound hv) hb hc (fun x k => l x (by simp [k])) e
    rw [bill]
    exact y.trans (Nat.add_le_add (cheaper ..) r)

theorem visit_sound {n u v a b z : ℕ} {w t : List ℕ} {p q : Bool}
    (h : visit u n w v a b z = true)
    (hv : v < 3) (ha : a < 16) (hb : b < 16) (l : bounded t) (e : ends b t)
    (r : z + bill p q v a b t ≤ 1920) : check u (w ++ t) = true := by
  induction t generalizing n w v a b z with
  | nil =>
    have d := bound hv ha hb l e p q
    have k : ¬ 1920 < z + distance v a b := by omega
    change b ≠ 0 at e
    cases n with
    | zero => simp [visit,k] at h
    | succ n =>
      simp only [visit,Bool.or_eq_true,decide_eq_true_eq,k,false_or,Bool.and_eq_true,
        beq_iff_eq,e] at h
      simpa using h.1
  | cons c t ih =>
    have d := bound hv ha hb l e p q
    have k : ¬ 1920 < z + distance v a b := by omega
    cases n with
    | zero => simp [visit,k] at h
    | succ n =>
      simp only [visit,Bool.or_eq_true,decide_eq_true_eq,k,false_or,Bool.and_eq_true] at h
      have hc := l c (by simp)
      have s : z + least v a b c + bill p q (StripeStencil.next v) b c t ≤ 1920 := by
        rw [bill] at r
        have := cheaper v a b c p q
        omega
      simpa using ih (checked h.2 hc) (next_bound hv) hb hc (fun i k => l i (by simp [k])) e s

theorem complete {u c : ℕ} {t : List ℕ} {p q : Bool} (hv : u < 3)
    (hc : c ≠ 0) (l : bounded (c::t)) (e : ends 0 (c::t))
    (k : run p q u (c::t) ≤ 1920) : check u (c::t) = true := by
  have r := l c (by simp)
  have v := checked (pass u hv) r
  simp only [Bool.or_eq_true,beq_iff_eq,hc,false_or] at v
  have h : least u 0 0 c + bill p q (StripeStencil.next u) 0 c t ≤ 1920 := by
    rw [run,bill] at k
    exact le_trans (Nat.add_le_add_right (cheaper ..) _) k
  exact visit_sound v (next_bound hv) (by decide) r (fun i b => l i (by simp [b])) e h

theorem classify {u c : ℕ} {t : List ℕ} {p q : Bool} (hv : u < 3)
    (hc : c ≠ 0) (l : bounded (c::t)) (e : ends 0 (c::t))
    (k : run p q u (c::t) ≤ 1920)
    (i : (c::t).any (fun a => bit a 0) = true)
    (j : p = true ∨ q = true → (c::t).any (fun a => bit a 3) = true) :
    p = false ∧ q = false ∧ (c::t) ∈ catalog (StripeStencil.next u) := by
  have a := complete hv hc l e k
  simp only [check,i,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,List.contains_iff_mem] at a
  cases p <;> cases q
  · exact ⟨rfl,rfl,a.1.resolve_left (not_lt_of_ge k)⟩
  all_goals
    have := j (by simp)
    simp only [this,Bool.not_true,Bool.false_eq_true,false_or] at a
    omega

end Dipolar.StripSound
