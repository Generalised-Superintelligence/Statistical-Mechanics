module

public import Thermal.PairBudget
public import Thermal.DistributedTest

/-!
# Separating the slowly decaying channel

Only the interaction without a first moment needs cancellation of
its mean. The remaining channels may depend arbitrarily on a whole
object. All of them enter the curvature estimate together.
-/

@[expose] public section
noncomputable section
open Finset Real Thermal.Hulls Thermal.HullGas Thermal.HullBounds
open Thermal.HullResponse Thermal.RemoteRows Thermal.PairBudget Thermal.HullTests

namespace Thermal.SoftChannel

variable {I Γ : Type*} [DecidableEq I] (G : Model I Γ)
variable (X : I → Γ → ℝ) (s : Γ → I → ℝ)

def excess (g k : Γ) := G.link g k - combine (G.body k) (s g) X k

def sumField (A : Finset Γ) (t : Γ → ℝ) (i : I) := ∑ g ∈ A, t g * s g i

structure Split (C R : I → I → ℝ) : Prop where
  obs : localTest G X
  nn : ∀ i j, 0 ≤ C i j
  rem : ∀ i j, 0 ≤ R i j
  main : ∀ g i, |s g i| ≤ rows G C g i
  rest : controls G R (excess G X s)

variable {G X s} {C R : I → I → ℝ} {A : Finset Γ} {t h : Γ → ℝ}
variable {D : Finset I} {M : ℝ}

theorem inside (u : localTest G X) {k : Γ} (b : G.body k ⊆ D) (a : I → ℝ) :
    combine D a X k = combine (G.body k) a X k := by
  symm
  apply sum_subset b
  intro i _ e
  have z := u i k
  rw [ite_eq_right e] at z
  rw [abs_nonpos_iff.mp z,mul_zero]

theorem triangle (x y : ℝ) : |x| ≤ |x-y| + |y| := by
  simpa only [sub_zero] using abs_sub_le x y 0

theorem both (u : Split G X s C R) :
    controls G (fun i j => C i j + R i j) G.link := by
  intro g k d
  have e := u.rest g k d
  have m : |combine (G.body k) (s g) X k| ≤ ∑ i ∈ G.body k, rows G C g i := by
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i b
    have o := u.obs i k
    rw [ite_eq_left b] at o
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) o).trans (u.main _ _)
  simp only [rows,sum_add_distrib]
  rw [add_comm]
  exact (triangle _ _).trans (add_le_add e m)

theorem bounded (u : Split G X s C R) (p : Outside G D A t) (r : full C M) (i : I) :
    |sumField s A t i| ≤ M := by
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ (collect p (c := fun _ => M) (C := C) (fun j S _ => r j S) i)
  exact sum_le_sum fun g a => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (p.scale _ a)).trans (u.main ..)

theorem residual (u : Split G X s C R) (p : Outside G D A t)
    (e : DomainField.agrees G D h (field G A t)) {c : I → ℝ} (v : across R D c) :
    dominated G D (h - combine D (sumField s A t) X) c := by
  intro k b
  rw [Pi.sub_apply,e _ b,inside u.obs b]
  refine le_trans (le_of_eq ?_) (PairBudget.bound u.rest p v k b)
  simp only [field,excess,combine,sumField,mul_sub,sum_sub_distrib,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (s := G.body k)]

variable [Fintype Γ] [DecidableEq Γ]

theorem linear (u : Split G X s C R) {η B : ℝ}
    (w : Dilute G (valid G) η B) (p : valid G D h) (r : full C M)
    {c : I → ℝ} (v : across R D c) (nn : ∀ i, 0 ≤ c i) :
    |avg G D 0 h| ≤ M * ∑ i ∈ D, |avg G D 0 (X i)| + η * ∑ i ∈ D, c i := by
  obtain ⟨A,t,m,e⟩ := p
  let f := combine D (sumField s A t) X
  have a := DistributedTest.small w (RemoteRows.zero G D) (residual u m e v) nn
  have b : |avg G D 0 f| ≤ M * ∑ i ∈ D, |avg G D 0 (X i)| := by
    unfold f
    rw [expected]
    exact HullTilt.small G D 0 _ X (fun i _ => bounded u m r i)
  have q : avg G D 0 (h - f) = avg G D 0 h - avg G D 0 f := by
    simp only [avg,HullGas.expect,total,Pi.sub_apply,sum_sub_distrib,mul_sub]
  rw [add_comm]
  refine le_trans ?_ (add_le_add a b)
  change _ ≤ |avg G D 0 (h - f)| + _
  rw [q]
  exact triangle _ _

end Thermal.SoftChannel
