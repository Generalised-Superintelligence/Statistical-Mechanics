module

public import Dipolar.WallShift

/-!
# A quantitative two-wall inequality

Two neighboring recurrences remove the unknown boundary value.
For a = q^j, b = q^k their exact difference is
  a-b = (1+b)(z₁-z₀) + (1+a)b(z₂-z₁).
In particular a change of run length incurs a cost for every ratio
0 < q < 1, without restricting the mixing measure to an interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Set
open Dipolar.WallShift Dipolar.LineRigidity

namespace Dipolar.WallSwitch

variable {a b q x y z : ℝ} {H j k : ℕ}

theorem two_steps (r : x = 1 - a*y) (s : y = 1 - b*z) :
    a-b = (1+b)*(y-x) + (1+a)*b*(z-y) := by
  rw [r,s]
  ring

theorem displacement (u : 0 ≤ a ∧ a ≤ 1) (v : 0 ≤ b ∧ b ≤ 1)
    (r : x = 1 - a*y) (s : y = 1 - b*z) :
    (a-b)^2 ≤ 8*((y-x)^2 + (z-y)^2) := by
  have c : 0 ≤ (1+a)*b := mul_nonneg (by linarith [u.1]) v.1
  have d : (1+a)*b ≤ 2 := by nlinarith [u.1,u.2,v.1,v.2]
  have t := pow_le_pow_left₀ c d 2
  have h : (1+b)^2 ≤ 4 := by nlinarith [v.1,v.2]
  have g (i j : ℝ) : (i+j)^2 ≤ 2*(i^2+j^2) := by nlinarith [sq_nonneg (i-j)]
  rw [two_steps r s]
  apply (g _ _).trans
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg (z-y)),
    mul_le_mul_of_nonneg_right h (sq_nonneg (y-x))]

theorem controls (p : 0 ≤ a) (u : a ≤ q) (w : q < 1) (x y : ℝ) :
    (1-q)*(y-x)^2 ≤ 4 * runDefect a x y := by
  have d : 1-q ≤ 4*((1-a)/(2*(1+a))) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [u,mul_nonneg (sub_nonneg.mpr w.le) (sub_nonneg.mpr (u.trans w.le))]
  rw [runDefect,← mul_assoc]
  exact mul_le_mul_of_nonneg_right d (sq_nonneg _)

theorem local_bound (u : 0 ≤ a ∧ a ≤ q) (v : 0 ≤ b ∧ b ≤ q) (w : q < 1)
    (r : x = 1 - a*y) (s : y = 1 - b*z) :
    (1-q)*(a-b)^2 ≤ 32*(runDefect a x y + runDefect b y z) := by
  have h := displacement ⟨u.1,u.2.trans w.le⟩ ⟨v.1,v.2.trans w.le⟩ r s
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr w.le),
    controls u.1 u.2 w x y,controls v.1 v.2 w y z]

theorem step (p : 0 < q) (w : q < 1) (e : j ≤ H) (t : j < k) :
    q^H * (1-q) ≤ q^j - q^k := by
  have l := pow_le_pow_of_le_one p.le w.le e
  have r := pow_le_pow_of_le_one p.le w.le (show j+1 ≤ k from t)
  rw [pow_succ] at r
  linarith only [r,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr w.le)]

theorem separated (p : 0 < q) (w : q < 1) (e : j ≤ H) (t : j ≠ k) :
    q^(2*H) * (1-q)^2 ≤ (q^j-q^k)^2 := by
  rw [Nat.mul_comm,pow_mul,← mul_pow]
  have l : 0 ≤ q^H * (1-q) := mul_nonneg (pow_nonneg p.le _) (sub_nonneg.mpr w.le)
  rcases lt_or_gt_of_ne t with i|i
  · exact pow_le_pow_left₀ l (step p w e i) _
  · rw [sub_sq_comm]
    exact pow_le_pow_left₀ l (step p w (i.le.trans e) i) _

variable {Ω : Type*} {T : Ω → Ω} {W : Set Ω} {ξ : Ω}

def event (T : Ω → Ω) (W : Set Ω) (H : ℕ) : Set Ω :=
  ⋃ i ∈ Finset.range H, returnPiece T W i ∩ ((T^[i+1]) ⁻¹' returnPiece T W i)ᶜ

theorem piece_iff : ξ ∈ returnPiece T W j ↔ returnTime T W ξ = j+1 := by
  classical
  refine ⟨returnTime_on_piece,?_⟩
  intro e
  unfold returnTime at e
  split at e
  · rename_i l
    exact (show Nat.find l = j by omega) ▸ Nat.find_spec l
  · omega

theorem read (e : ξ ∈ event T W H) :
    ξ ∈ W ∧ returnTime T W ξ ≤ H ∧ returnTime T W ξ ≠ returnTime T W (nextWall T W ξ) := by
  obtain ⟨j,f⟩ := mem_iUnion.mp e
  obtain ⟨t,r,k⟩ := mem_iUnion.mp f
  refine ⟨r.1,by rw [returnTime_on_piece r]; exact Finset.mem_range.mp t,?_⟩
  rw [nextWall,returnTime_on_piece r]
  exact fun l => k (piece_iff.mpr l.symm)

theorem keep (e : ξ ∉ event T W H) (p : 0 < returnTime T W ξ) (u : returnTime T W ξ ≤ H) :
    returnTime T W (nextWall T W ξ) = returnTime T W ξ := by
  obtain ⟨i,t⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [nextWall,t]
  by_contra g
  exact e (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),
    piece_iff.mpr t,fun z => g (piece_iff.mp z)⟩⟩)

end Dipolar.WallSwitch
