module

public import Dipolar.StripStep

/-!
# Tuning the whole sequence of area cutoffs

A finite comparison theorem. At cutoff zero there is only the pure
filling. Suppression, the pressure estimate, and contraction of the
pressure difference at later cutoffs are consequences of the finite
tests. The displacement estimate is uniform in the volume.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Dipolar.PlaneKernel Dipolar.EdgeBoundary
open Dipolar.StaticField Dipolar.HoleSwap Dipolar.StripStep
open Thermal Thermal.SecantRoot

namespace Dipolar.TunedStrip

variable {W Λ Ω : Type*} [Zero W] (A : Data W Λ Ω)

def initial :=
  ∀ q D f, allowed A.m A.v A.r D f →
    (A.P 0 0 q D f).states.Nonempty ∧ U A 0 0 q D f = 0

def admissible :=
  ∀ n x a, old A n x a → a false - a true = x → |x| ≤ 1 → Tests A n x a

structure Roots (z : ℕ → ℝ) (w : ℝ) : Prop where
  start : z 0 = 0
  balance : ∀ n, balanced A n (z n)
  displacement : ∀ n, |z (n+1) - z n| ≤ step (η A) n
  limit : Tendsto z atTop (𝓝 w)
  small : |w| ≤ 8*η A
  tail : ∀ n, |w - z n| ≤ 8*η A*radius n

variable {A} (b : Rates A) (h : initial A) (s : admissible A)

include b h in
theorem base : balanced A 0 0 := by
  refine ⟨0,⟨fun _ => le_rfl,b.bound,fun q D f p => (h q D f p).1,?_⟩,sub_self _⟩
  intro q D f p
  change |U A 0 0 q D f - D.card*(0:ℝ)| ≤ _
  rw [(h q D f p).2,mul_zero,sub_zero,abs_zero]
  exact mul_nonneg b.bound (Nat.cast_nonneg _)

include b h s in
theorem construct : ∃ z w, Roots A z w := by
  have advance (n : ℕ) (x : ℝ) (g : balanced A n x) (j : |x| ≤ 1) :
      ∃ y, balanced A (n+1) y ∧ |y-x| ≤ step (η A) n := by
    obtain ⟨a,k,l⟩ := g
    exact StripStep.advance b k (s n x a k l j) l
  obtain ⟨z,w,t,u,v,k,l,i⟩ := walk b.nn b.small (base b h) advance
  exact ⟨z,w,t,u,v,k,l,i⟩

variable {z : ℕ → ℝ} {w : ℝ} (r : Roots A z w)
include b r

theorem bound (n : ℕ) : |z n| ≤ 1 := by
  have h := later b.nn r.displacement 0 n (Nat.zero_le n)
  rw [r.start,sub_zero,show radius 0 = 1 by simp [radius],mul_one] at h
  exact (h.trans (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) b.nn)
    (positive n).le))).trans b.small

theorem inside (n : ℕ) :
    z (n+1) ∈ strip (z n) (radius n) ∧ w ∈ strip (z n) (radius n) :=
  ⟨mem.mpr ((r.displacement n).trans (fits (by linarith only [b.small]) n)),
    mem.mpr ((r.tail n).trans (mul_le_of_le_one_left (positive n).le b.small))⟩

include s in
theorem vacancy (n : ℕ) (q : Λ) (D : Finset Site) (i : Site) (hi : i ∈ D) :
    1 - Real.exp (U A (n+1) w q (D.erase i) 0) / Real.exp (U A (n+1) w q D 0) ≤ η A := by
  obtain ⟨a,p,k⟩ := r.balance n
  have y := s n (z n) a p k (bound b r n)
  have v := (inside b r n).2
  obtain ⟨t,_⟩ := y.step w v q D
  obtain ⟨u⟩ := AreaStep.bounds p (y.near w v) b.cost b.pos t
  let _ := t.finite
  let _ := t.eq
  let _ := t.same
  have o := absent u.system.main (MarkInteraction.shorter u.system) A.m t.G t.T D
  rw [AreaCosts.zero t,t.exact _ (erase_subset ..) 0 (StripStep.zero y v _),
    show StaticField.score t.G t.T 0 = 0 by ext; simp [StaticField.score],
    Real.exp_log (HullGas.positive ..),Real.exp_log (HullGas.positive ..)]
  exact PressureRemoval.occupied (MarkPressure.dilute u) o i hi

include s in
theorem live (n : ℕ) (q : Λ) (D : Finset Site) :
    (A.P (n+1) w q D 0).states.Nonempty := by
  obtain ⟨a,p,k⟩ := r.balance n
  have y := s n (z n) a p k (bound b r n)
  have v := (inside b r n).2
  exact y.live w v q D 0 (StripStep.zero y v D)

end Dipolar.TunedStrip
