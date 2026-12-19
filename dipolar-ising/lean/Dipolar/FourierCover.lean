module

public import Dipolar.CornerChart

/-!
# Assembling the closed regions

A near region may use a different share of the radial remainder
than its neighbors. All regions use the same diagonal constant.
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.CornerChart Dipolar.CornerCore Dipolar.EdgeIntervals
open Dipolar.SecondPolynomial (X)

namespace Dipolar.FourierCover

def Covers (h b f : ℕ) (o : Bool) (l r : ℝ) :=
  ∀ t ∈ Icc l r, ∃ g, g ≤ b ∧ Strip h g f o t t

variable {h f b g k l r a : ℕ} {x y u v t : ℝ} {o : Bool} {z : Table}

theorem certified (d : Verified h z b) (check : tile k h l r a g f z o = true)
    (p : 0 < a) (w : l < r) (q : r ≤ 2*a) (e : g ≤ b) :
    Covers h b f o (l/a) (r/a) := by
  have i := strip check d p w q
  intro t ht
  exact ⟨g,e,fun j hj => i j (by obtain ⟨_,_⟩ := hj;exact (show j=t by linarith).symm ▸ ht)⟩

theorem Covers.join (i : Covers h b f o x y) (j : Covers h b f o y u) :
    Covers h b f o x u := by
  intro t ht
  rcases le_total t y with a|a
  · exact i t ⟨ht.1,a⟩
  · exact j t ⟨a,ht.2⟩

theorem fraction (i : 0 ≤ x) (j : x ≤ y) :
    ∃ w ∈ Icc (0:ℝ) (1/2), x = (x+y)*w ∧ y = (x+y)*(1-w) := by
  rcases eq_or_lt_of_le i with p|p
  · subst x
    exact ⟨0,by norm_num,by ring,by ring⟩
  have p₁ : 0 < x+y := by linarith
  refine ⟨x/(x+y),⟨by positivity,?_⟩,?_,?_⟩
  · rw [div_le_iff₀ p₁];linarith
  · field_simp
  · field_simp;ring

theorem near_half (d : Verified h z b) (e : Covers h b f false 0 2) (l : X x ≤ X y)
    (r : X x+X y ≤ 2) : Paid h f x y := by
  have p := (SecondPolynomial.range x).1
  have q := (SecondPolynomial.range y).1
  obtain ⟨g,t,u⟩ := e _ ⟨add_nonneg p q,r⟩
  obtain ⟨w,k,a,j⟩ := fraction p l
  have m := axis (add_nonneg p q) r
  exact pay d t (near m) (u _ ⟨le_rfl,le_rfl⟩ w k _ _ _ a j m)

theorem far_half (d : Verified h z b) (e : Covers h b f true 0 2) (l : X y ≤ X x)
    (r : 2 ≤ X x+X y) : Paid h f x y := by
  have p := sub_nonneg.mpr (SecondPolynomial.range x).2
  have q := sub_nonneg.mpr (SecondPolynomial.range y).2
  obtain ⟨g,t,u⟩ := e _ ⟨add_nonneg p q,by linarith⟩
  obtain ⟨w,k,a,j⟩ := fraction p (sub_le_sub_left l 2)
  exact pay d t (far r) (u _ ⟨le_rfl,le_rfl⟩ w k _ _ _
    (by simp [reflect];linarith only [a])
    (by simp [reflect];linarith only [j]) (by norm_num [radius,X]))

theorem assemble (d : Verified h z b) (e : Covers h b f false 0 2) (j : Covers h b f true 0 2) :
    Complete h f := by
  intro x y
  rcases le_total (X x+X y) 2 with i|i
  · rcases le_total (X x) (X y) with l|l
    · exact near_half d e l i
    · exact swap (near_half d e l (by linarith))
  · rcases le_total (X y) (X x) with l|l
    · exact far_half d j l i
    · exact swap (far_half d j l (by linarith))

end Dipolar.FourierCover
