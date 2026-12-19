module

public import Dipolar.MarkedLines

/-!
# A rectangular reduction throughout the staggered sequence

Six marked plaquettes meet at least five lines, counting rows and
columns together. The resulting bound is 1.44 in the units of the
Hamiltonian, uniformly up to the accumulation point.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.Stationary Dipolar.SparseCorners Dipolar.CornerArray
open Dipolar.PlaneKernel (Site)
open Dipolar.PatternTable Dipolar.FiniteChange Dipolar.RectangleFlip
open Dipolar.MarkedLines
namespace Dipolar.StaggeredReduction

variable {u : Array2} {l r : ℤ} {A : Finset Site} {S T : Finset ℤ}
  {h : ℕ} {J : ℝ} {x y : Config} {D : Finset Site}

theorem count (k : 6 ≤ A.card) :
    5 ≤ (A.image Prod.fst).card + (A.image Prod.snd).card := by
  have s : A ⊆ A.image Prod.fst ×ˢ A.image Prod.snd :=
    fun a e => mem_product.mpr ⟨mem_image_of_mem Prod.fst e,mem_image_of_mem Prod.snd e⟩
  have n := k.trans (card_le_card s)
  rw [card_product] at n
  by_contra! t
  let a := (A.image Prod.fst).card
  let b := (A.image Prod.snd).card
  have d : (6:ℤ) ≤ (a:ℤ)*b := by exact_mod_cast n
  have e : (a:ℤ)+b ≤ 4 := by dsimp [a,b]; omega
  nlinarith [sq_nonneg ((a:ℤ)-b),sq_nonneg ((a:ℤ)+b),Nat.cast_nonneg (α:=ℤ) a,Nat.cast_nonneg (α:=ℤ) b]

theorem lower (p : integral u) (b : l < r) (v : padded u l r)
    (s : A ⊆ Ico l r ×ˢ Ico l r) (k : ∀ a ∈ A, entry u a.1 a.2 ≠ 0)
    (n : 6 ≤ A.card) :
    36/25 ≤ ∑ a ∈ Ico l r ×ˢ Ico l r, charge u a.1 a.2 := by
  have c : (5:ℝ) ≤ ((A.image Prod.fst).card:ℝ) + (A.image Prod.snd).card := by
    exact_mod_cast count n
  have d : (6:ℝ) ≤ A.card := by exact_mod_cast n
  have a : (A.card:ℝ) ≤ ∑ z ∈ Ico l r ×ˢ Ico l r, entry u z.1 z.2 ^ 2 := by
    have e := sum_le_sum (s := A) (fun i h => RowVariation.unit (p i.1 i.2) (k i h))
    rw [sum_const,nsmul_eq_mul,mul_one] at e
    exact e.trans (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sq_nonneg _)
  simp only [charge,sum_add_distrib,← mul_sum]
  linarith only [a,c,d,projects p b v s k,columns p b v s k]

theorem small (w : LinePhase.band true J h) (k : family true J x) (t : Agrees D x y)
    (f : limited (delta x y) S T) (e : difference J D x y < 36/25) :
    sparse (delta x y) := by
  have z := k
  rw [← staggered w] at z
  have g := (CheckerLaw.local_iff (Or.inr w) |>.mp z).1
  intro A a
  obtain ⟨l,r,b,v,s⟩ := choose f A
  have p := LocalPenalty.price w k t (Ico l r ×ˢ Ico l r)
  have i (z : Site) : GradientPrice.price (shift z y) = charge (delta x y) z.1 z.2 :=
    price_eq g y z.1 z.2
  simp_rw [i] at p
  by_contra! n
  exact e.not_ge ((lower (integer g y) b v s (fun z h => div_ne_zero (a z h) (by norm_num)) n).trans p)

theorem rectangle (w : LinePhase.band true J h) (k : family true J x)
    (t : Agrees D x y) (z : y ≠ x) (e : difference J D x y < 36/25) :
    ∃ p m n, 0 < m ∧ 0 < n ∧ reversal x y (boxAt p m n) ∧ alternating x (boxAt p m n) := by
  have f : limited (delta x y) (D.image Prod.fst) (D.image Prod.snd) := by
    intro i j v
    have u : (i,j) ∈ D := by_contra fun l => (changed _ _ _ _).mp v (t _ l)
    exact ⟨mem_image_of_mem Prod.fst u,mem_image_of_mem Prod.snd u⟩
  exact rectangle_of_sparse f z (small w k t f e)

end Dipolar.StaggeredReduction
