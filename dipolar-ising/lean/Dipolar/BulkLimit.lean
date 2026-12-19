module

public import Dipolar.RestrictedPressure

/-!
# Passing finite inequalities to bulk coefficients

A perimeter error determines the bulk coefficient uniquely. Any
volume bound for a difference of two log sums passes to a difference
of their coefficients. The perimeter constants may be unrelated.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.EdgeBoundary Dipolar.SpectralLaw
open Dipolar.PeriodPath (east north)

namespace Dipolar.BulkLimit

theorem side (n : ℕ) : (interval n).card = n+1 := by
  simp only [interval,Int.card_Icc]
  omega

theorem length (n : ℕ) : (SpectralLaw.box n).card = (n+1)^2 := by
  rw [SpectralLaw.box,card_product,side,pow_two]

theorem boundary (n : ℕ) : perimeter (SpectralLaw.box n) ≤ 4*(n+1) := by
  let I := interval n
  have x : exits (SpectralLaw.box n) (east 1) ⊆ {(n:ℤ)} ×ˢ I := by
    intro i b
    simp only [exits,mem_filter,SpectralLaw.box,interval,mem_product,mem_Icc,east,Prod.fst_add,Prod.snd_add] at b
    simp only [I,interval,mem_product,mem_singleton,mem_Icc]
    omega
  have y : exits (SpectralLaw.box n) (-east 1) ⊆ {(0:ℤ)} ×ˢ I := by
    intro i b
    simp only [exits,mem_filter,SpectralLaw.box,interval,mem_product,mem_Icc,east,Prod.fst_add,Prod.snd_add,
      Prod.fst_neg,Prod.snd_neg] at b
    simp only [I,interval,mem_product,mem_singleton,mem_Icc]
    omega
  have z : exits (SpectralLaw.box n) (north 1) ⊆ I ×ˢ {(n:ℤ)} := by
    intro i b
    simp only [exits,mem_filter,SpectralLaw.box,interval,mem_product,mem_Icc,north,Prod.fst_add,Prod.snd_add] at b
    simp only [I,interval,mem_product,mem_singleton,mem_Icc]
    omega
  have w : exits (SpectralLaw.box n) (-north 1) ⊆ I ×ˢ {(0:ℤ)} := by
    intro i b
    simp only [exits,mem_filter,SpectralLaw.box,interval,mem_product,mem_Icc,north,Prod.fst_add,Prod.snd_add,
      Prod.fst_neg,Prod.snd_neg] at b
    simp only [I,interval,mem_product,mem_singleton,mem_Icc]
    omega
  have e := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (card_le_card x)
    (card_le_card y)) (card_le_card z)) (card_le_card w)
  simp only [I,card_product,card_singleton,side,one_mul,mul_one] at e
  unfold perimeter
  omega

theorem vanishing {x c : ℝ}
    (u : ∀ D : Finset Site, D.card * x ≤ c * perimeter D) : x ≤ 0 := by
  by_contra! h
  obtain ⟨n,t⟩ := exists_nat_gt (4*|c|/x)
  have z : ((n:ℝ)+1)*x > 4*|c| := by
    linarith only [(div_lt_iff₀ h).mp t,h]
  have p : (perimeter (SpectralLaw.box n):ℝ) ≤ 4 * ((n:ℝ)+1) := by exact_mod_cast boundary n
  have e := (u (SpectralLaw.box n)).trans (mul_le_mul (le_abs_self _) p (by positivity) (abs_nonneg c))
  rw [length,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at e
  linarith only [e,mul_lt_mul_of_pos_left z (show (0:ℝ) < n+1 by positivity)]

variable {U V : Finset Site → ℝ} {x y a : ℝ}

def tracks (U : Finset Site → ℝ) (x : ℝ) :=
  ∃ c : ℝ, ∀ D : Finset Site, |U D - D.card*x| ≤ c*perimeter D

theorem compare (u : tracks U x) (v : tracks V y)
    (w : ∀ D : Finset Site, U D - V D ≤ D.card*a) : x-y ≤ a := by
  obtain ⟨c,h⟩ := u
  obtain ⟨d,t⟩ := v
  rw [← sub_nonpos]
  refine vanishing (c := c+d) (fun D => ?_)
  linarith only [(abs_le.mp (h D)).1,(abs_le.mp (t D)).2,w D]

theorem unique (u : tracks U x) (v : tracks U y) : x = y := by
  have b (D : Finset Site) : U D - U D ≤ D.card*(0:ℝ) := by simp
  exact le_antisymm (sub_nonpos.mp (compare u v b)) (sub_nonpos.mp (compare v u b))

theorem nonneg (u : tracks U x) (v : ∀ D, 0 ≤ U D) : 0 ≤ x := by
  obtain ⟨c,h⟩ := u
  refine neg_nonpos.mp (vanishing (x := -x) (c := c) ?_)
  intro D
  linarith only [(abs_le.mp (h D)).2,v D]

end Dipolar.BulkLimit
