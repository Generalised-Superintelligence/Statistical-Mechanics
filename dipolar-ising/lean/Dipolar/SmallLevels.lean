module

public import Dipolar.SmallMarks
public import Dipolar.SmallSearch

/-!
# Representing a defect by at most three slabs
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel
open Dipolar.StripeStrip (row)
open Dipolar.SecondLevels
open Dipolar.SmallScan (cap fit)
open Dipolar.SmallMarks (Candidate)
open scoped Classical
namespace Dipolar.SmallLevels

theorem choose {l r : ℤ} {H : ℕ} (h : l ≤ r) (S : Finset ℤ)
    (s : S ⊆ Ico l r) (c : S.card ≤ if H = 5 then 0 else 2) :
    ∃ a b t : ℤ, l ≤ a ∧ a < b ∧ b < t ∧ r ≤ t ∧
      (H = 5 → b = a+1 ∧ t = b+1) ∧
      ∀ j : ℤ, j ∈ S ∨ (r ≤ j ∧ j < t) → j = a ∨ j = b := by
  by_cases k : H = 5
  · rw [ite_eq_left k] at c
    refine ⟨r,r+1,r+2,h,by omega,by omega,by omega,by intros;omega,?_⟩
    rw [card_eq_zero.mp (by omega : S.card = 0)]
    simp;omega
  rw [ite_eq_right k] at c
  obtain ⟨a,b,t,x,y,z,v,d⟩ := cuts h S s c
  exact ⟨a,b,t,x,y,z,v,fun e => (k e).elim,d⟩

theorem representation {H w : ℕ} {A : Finset Site} (p : A.Nonempty) (c : Candidate H w A) :
    ∃ n l f, positive n ∧ bounded f ∧ (H = 5 → n.b = 1 ∧ n.c = 1) ∧ encodes n l f A := by
  obtain ⟨l,r,h,q,u⟩ := SmallMarks.interior c p
  obtain ⟨a,b,t,al,ab,bt,rt,more,jumps⟩ := choose (H:=H) h _ (filter_subset ..) u
  let m : Span := ⟨(a+1-l).toNat,(b-a).toNat,(t-b).toNat⟩
  let g := fun i => pack (row A l i) (row A (a+1) i) (row A (b+1) i)
  have d (j : ℤ) (x : l ≤ j) (z : j < t) (e : j ≠ a) (k : j ≠ b) :
      row A j = row A (j+1) := by
    by_contra w
    have i := jumps j (by
      rcases lt_or_ge j r with b'|b'
      · exact .inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨x,b'⟩,w⟩)
      exact .inr ⟨b',z⟩)
    omega
  have y (j i : ℤ) (e : l ≤ i) (k : j ≤ t) (a' : i ≤ j)
      (s₁ : j ≤ a ∨ a < i) (s₂ : j ≤ b ∨ b < i) :
      (row A j) = row A i :=
    StripBlocks.flat _ a' (fun z f g => d z (by omega) (by omega) (by omega) (by omega))
  have j (i z : ℤ) : (i,z) ∈ A ↔ row A z i = true := by simp [row]
  refine ⟨m,l,g,by unfold positive m;dsimp;omega,fun i => (bits ..).2.2.2.1,?_,?_⟩
  · intro z
    have d' := more z
    dsimp [m]
    omega
  intro i k
  simp only [flag,m,g,(bits ..).1,(bits ..).2.1,(bits ..).2.2.1]
  split_ifs
  · simp only [iff_false]
    exact fun e => (not_le.mpr (by omega : l+k < l)) (q _ e).1
  · rw [j,y _ l le_rfl (by omega) (by omega) (by omega) (by omega)]
  · rw [j,y _ (a+1) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [j,y _ (b+1) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [iff_false]
  exact fun e => (not_le.mpr (by omega : r < l+k)) (q _ e).2

end Dipolar.SmallLevels
