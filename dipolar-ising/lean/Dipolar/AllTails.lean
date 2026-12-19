module

public import Dipolar.FourthTail
public import Dipolar.ShiftedGamma

/-!
# Tail dominance for every pair of consecutive stripe widths

The four odd moments give a uniform minorant of the central part.
The linear moment is the only one whose sign can be adverse. Off
the central frequency the cubic term alone can absorb this loss.
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.WeightTails Dipolar.TailMoments Dipolar.OddTail
open Dipolar.ShiftedGamma Dipolar.Quadrature Dipolar.ZeroMode

namespace Dipolar.AllTails

variable {h L : ℕ}

theorem estimate {m a b c d : ℝ} (p : 0 < m) (u : a ≤ 0) (v : 0 ≤ b)
    (w : 0 ≤ c) (z : 0 ≤ d) (g : 0 ≤ blend m a b c d) :
    0 ≤ (1004/1000*a) * (integrated 1 / m^3) + (94/100*b) * (integrated 3 / m^5) +
      (94/100*c) * (integrated 5 / m^7) + (94/100*d) * (integrated 7 / m^9) := by
  have j := mul_le_mul_of_nonpos_right first (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg p.le 6) u)
  have k := mul_le_mul_of_nonneg_right third (mul_nonneg (pow_nonneg p.le 4) v)
  have r := mul_le_mul_of_nonneg_right fifth (mul_nonneg (pow_nonneg p.le 2) w)
  have s := mul_le_mul_of_nonneg_right seventh z
  unfold blend at g
  field_simp
  linarith only [g,j,k,r,s]

theorem central_test (w : 1 ≤ L) (l : L < h) (e : h ≠ 4 ∨ L ≠ 1) :
    Minorant (tails h L) 0 := by
  have q : 2 ≤ h := by omega
  have a := powers w l.le (le_refl 3)
  have b := powers w l.le (by decide : 3 ≤ 5)
  have c := powers w l.le (by decide : 3 ≤ 7)
  have step (r : ℝ) (p : 0 < r) (u : r < 1) :=
    truncation w l.le (neg_nonneg.mpr (log_nonpos p.le u.le))
  rcases le_total 0 (moment h L 1) with t|t
  · refine ⟨_,_,constant 0,by norm_num,?_⟩
    intro r p u
    have f := neg_nonneg.mpr (log_nonpos p.le u.le)
    have i := step r p u
    rw [neg_neg,exp_log p] at i
    exact le_trans (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (term_nonneg _ _ f) t) (mul_nonneg (term_nonneg _ _ f) a))
      (mul_nonneg (term_nonneg _ _ f) b)) (mul_nonneg (term_nonneg _ _ f) c)) i
  have v := ((((ShiftedGamma.value q 1).smul (1004/1000 * moment h L 1)).add
    ((ShiftedGamma.value q 3).smul (94/100 * moment h L 3))).add
    ((ShiftedGamma.value q 5).smul (94/100 * moment h L 5))).add
    ((ShiftedGamma.value q 7).smul (94/100 * moment h L 7))
  refine ⟨_,_,v,estimate (by unfold width;positivity) t a b c
    (TailCertificate.combined w l e),?_⟩
  intro r p u
  have i := step r p u
  rw [neg_neg,exp_log p] at i
  have j := mul_le_mul_of_nonpos_right (enclosure q p u 1).2 t
  have k := mul_le_mul_of_nonneg_right (enclosure q p u 3).1 a
  have m := mul_le_mul_of_nonneg_right (enclosure q p u 5).1 b
  have n := mul_le_mul_of_nonneg_right (enclosure q p u 7).1 c
  linarith only [i,j,k,m,n]

theorem nonnegative (w : 1 ≤ L) (l : L < h) : 0 ≤ balance h L := by
  have v := average w l.le
  have a : Minorant (tails h L) 0 := by
    by_cases u : h = 4 ∧ L = 1
    · obtain ⟨rfl,rfl⟩ := u
      obtain ⟨g,x,i,b,q⟩ := FourthTail.quarticBound
      exact ⟨g,x,i,le_trans (by norm_num) b,q⟩
    · exact central_test w l (by tauto)
  obtain ⟨_,_,i,b,q⟩ := a
  have j := EdgeMean.lower (b := 0) v.1 i q (fun _ p r => small_ratio w l.le p r)
  rw [mul_zero,add_zero,v.2] at j
  exact b.trans j

theorem dominates (h : ℕ) : TriangleLift.Dominates h (TriangleLift.split h) := by
  intro j hj
  obtain ⟨p,q⟩ := mem_Ico.mp hj
  have z := nonnegative (h:=h) (L:=h-j) (by omega) (by omega)
  rw [balance,show h-(h-j)=j by omega] at z
  exact z

end Dipolar.AllTails
