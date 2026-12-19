module

public import Dipolar.ReferenceCharge
public import Dipolar.ReferenceSigns

/-!
# Certified positivity inside the reference rectangle

For squared frequency X between l and r use X = (l+r u)/(1+u).
The positive common multiplier is the 34th power of the product
of the two denominators, times the integer units of the sum.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.Packed Dipolar.ReferenceCode Dipolar.WindowProfile
open Dipolar.ReferenceRadial Dipolar.ReferenceCharge Dipolar.TaylorMesh Dipolar.OddMesh
open Dipolar.Frequency (area)
open Dipolar.TailMoments (width)

namespace Dipolar.ReferencePolynomial

variable {u v x y U V : ℝ} {dx dy p q : Code} {r : ℕ} {w : Zone}

theorem multiplier : 0 < ReferenceRadial.size := by
  unfold ReferenceRadial.size unit common
  have e : 0 < M := by decide
  positivity

theorem cost_sub (w : Zone) (x y : ℝ) (r : ℕ) :
    sample 96 (diff x y) - sample 96 (cost w x y r) = sample 96 (part w x y (r/256)) := by
  rw [sample,sample,← sum_sub_distrib]
  rfl

theorem formula (a : 0 ≤ u) (b : 0 ≤ v) (e : Gives bits stride u v dx U)
    (f : Gives bits stride u v dy V) (g : Gives bits stride u v p (U*x^2))
    (h : Gives bits stride u v q (V*y^2)) (z : r ≤ 1) (w : Zone) :
    Gives bits stride u v
      (2*(radial (dx*dy) (p*dy) (q*dx)-bill w r dx dy p q) -
        lit (193*want w*M^8*common)*(p*q*(dx*dy)^33))
      (2*(U*V)^34*ReferenceRadial.size*(sample 96 (part w x y (r/256)) - width 96*TaylorMesh.lower w x y)) := by
  have g' : Gives bits stride u v (p*dy) (U*V*x^2) := by rw [mul_right_comm];exact g.mul f
  have h' : Gives bits stride u v (q*dx) (U*V*y^2) := by
    rw [mul_comm U,mul_right_comm];exact h.mul e
  have i := radial_sum a b (e.mul f) g' h'
  have j := charge a b e f g h z w
  have k := (constant (193*want w*M^8*common)).mul ((g.mul h).mul ((e.mul f).pow 33))
  have l := ((constant 2).mul (i.sub j)).sub k
  rw [← mul_sub,cost_sub] at l
  change Gives _ _ _ _ (lit 2 * _ - _) _
  convert l using 1
  unfold TaylorMesh.lower width area ReferenceRadial.size unit
  push_cast
  ring

theorem parameter (l h : ℕ) (t : (l:ℝ) ≤ x^2) (w : x^2 < h) :
    ∃ u : ℝ, 0 ≤ u ∧ (l:ℝ)+h*u = (1+u)*x^2 := by
  have v := sub_pos.mpr w
  exact ⟨(x^2-l)/(h-x^2),div_nonneg (sub_nonneg.mpr t) v.le,by field_simp;ring⟩

theorem positive (z : r ≤ 1) (p : (lowX w:ℝ) ≤ x^2) (q : x^2 < topX w)
    (e : (lowY w:ℝ) ≤ y^2) (f : y^2 < 10) : Sufficient w x y (r/256) := by
  obtain ⟨u,a,i⟩ := parameter _ _ p q
  obtain ⟨v,b,j⟩ := parameter (lowY w) 10 e (by simpa using f)
  have c : Gives bits stride u v 1 1 := by
    simpa using! (constant 1 : Gives bits stride u v _ _)
  have X := (constant (lowX w)).add ((constant (topX w)).mul
    (first : Gives bits stride u v _ _))
  have Y := (constant (lowY w)).add ((constant 10).mul (second : Gives bits stride u v _ _))
  rw [i] at X
  rw [j] at Y
  have l := formula a b (c.add first) (c.add second) X Y z w
  have t := l.nonneg a b (ReferenceSigns.all w r z)
  have h := multiplier
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right t (by positivity))

end Dipolar.ReferencePolynomial
