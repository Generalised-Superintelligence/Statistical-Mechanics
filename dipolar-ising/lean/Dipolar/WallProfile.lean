module

public import Dipolar.WallMargin

/-!
# Horizontal bond correlations at a stripe wall

At either endpoint of a run the two bonds at distance k cancel
unless k is a multiple of the width. In the interior both bonds
at distance one have positive sign.
-/

@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open Dipolar.PhysicalMix Dipolar.Periodization Dipolar.KernelBounds
open Dipolar.StrongPlaquette Dipolar.RectangleSplit

open Dipolar.PlaneEnergy Dipolar.PatternTable
open Dipolar.SpectralGap (sign sign_zero sign_one sign_norm sign_neg)
namespace Dipolar.WallProfile

def bond (w : ℕ) (i k : ℤ) := run w i * (run w (k+i) + run w (-k+i)) / 2
def right (w : ℕ) (i : ℤ) := i % (w:ℤ) = w-1
def wall (w : ℕ) (i : ℤ) := i % (w:ℤ) = 0 ∨ right w i

variable {w : ℕ}

theorem quotient (p : 0 < w) (i : ℤ) : run w i = sign (i/(w:ℤ)) := by
  simp only [run,GibbsStripes.remainder p,SpectralGap.sign,Periodization.mode,
    ite_true,neg_one_zpow_eq_ite,Int.even_iff]

theorem square (w : ℕ) (i : ℤ) : run w i * run w i = 1 := by
  unfold run
  split <;> norm_num

theorem nonzero (w : ℕ) (i : ℤ) : run w i ≠ 0 := by
  unfold run
  split <;> norm_num

theorem offset (p : 0 < w) (i k : ℤ) :
    run w (k+i) = sign ((k+i%(w:ℤ))/(w:ℤ)) * run w i := by
  have z : (w:ℤ) ≠ 0 := by omega
  have eq : (k+i)/(w:ℤ) = (k+i%(w:ℤ))/(w:ℤ) + i/(w:ℤ) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv i (w:ℤ),← add_assoc,Int.add_mul_ediv_left _ _ z]
  rw [quotient p,quotient p,eq,sign_add]

theorem shift (p : 0 < w) (i : ℤ) : run w (i+w) = -run w i := by
  have e : (i+(w:ℤ))/(w:ℤ) = i/(w:ℤ) + 1 := by
    simpa using Int.add_mul_ediv_left i 1 (by omega : (w:ℤ) ≠ 0)
  rw [quotient p,quotient p,e,sign_add,SpectralGap.sign_one,mul_neg_one]

theorem symmetry (w : ℕ) (i k : ℤ) : bond w i (-k) = bond w i k := by
  simp only [bond,neg_neg,add_comm (run w (-k+i))]

theorem origin (w : ℕ) (i : ℤ) : bond w i 0 = 1 := by
  simp only [bond,zero_add,neg_zero,mul_add,square]
  norm_num

theorem bound (w : ℕ) (i k : ℤ) : ‖bond w i k‖ ≤ 1 := by
  unfold bond run
  split_ifs <;> norm_num

theorem alternate (p : 0 < w) (i k : ℤ) : bond w i (k+w) = -bond w i k := by
  have h : run w (-(k+(w:ℤ))+i) = -run w (-k+i) := by
    have e := shift p (-(k+(w:ℤ))+i)
    rw [show -(k+(w:ℤ))+i + w = -k+i by ring] at e
    exact neg_eq_iff_eq_neg.mp e.symm
  rw [bond,bond,h,add_right_comm k,shift p]
  ring

theorem first (p : 0 < w) (i : ℤ) : bond w i w = -1 := by
  simpa only [zero_add,origin] using alternate p i 0

theorem at_wall (p : 0 < w) {i k : ℤ} (r : wall w i) (u : 0 < k) (v : k < w) :
    bond w i k = 0 := by
  have t : (0:ℤ) < w := by omega
  rw [bond,offset p i k,offset p i (-k)]
  rcases r with r|r
  · rw [r,add_zero,add_zero,Int.ediv_eq_zero_of_lt u.le v,
      (Int.ediv_eq_iff_of_pos t).mpr (show -1 * (w:ℤ) ≤ -k ∧ -k < -1 * (w:ℤ) + w by
        simp only [neg_one_mul]; omega),SpectralGap.sign_neg,SpectralGap.sign_one,sign_zero]
    ring
  · unfold right at r
    have e : (k+i%(w:ℤ))/(w:ℤ) = 1 := (Int.ediv_eq_iff_of_pos t).mpr (by simp only [one_mul]; omega)
    have f : (-k+i%(w:ℤ))/(w:ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [e,f,SpectralGap.sign_one,sign_zero]
    ring

theorem interior (p : 0 < w) {i : ℤ} (r : ¬wall w i) : bond w i 1 = 1 := by
  have t : (0:ℤ) < w := by omega
  have a := Int.emod_nonneg i t.ne'
  have b := Int.emod_lt_of_pos i t
  unfold wall right at r
  have e : (1+i%(w:ℤ))/(w:ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f : (-1+i%(w:ℤ))/(w:ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [bond,offset p i 1,offset p i (-1),e,f,sign_zero,one_mul,mul_add,square]
  norm_num

theorem end_step (p : 0 < w) (i : ℤ) :
    run w (i+1) = -run w i ↔ right w i := by
  have t : (0:ℤ) < w := by omega
  have a := Int.emod_nonneg i t.ne'
  have b := Int.emod_lt_of_pos i t
  rw [add_comm,offset p i 1]
  unfold right
  by_cases h : i%(w:ℤ) = w-1
  · have e : (1+i%(w:ℤ))/(w:ℤ) = 1 := (Int.ediv_eq_iff_of_pos t).mpr (by simp only [one_mul]; omega)
    rw [e,SpectralGap.sign_one,neg_one_mul]
    exact iff_of_true rfl h
  · have e : (1+i%(w:ℤ))/(w:ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [e,sign_zero,one_mul]
    exact iff_of_false (fun eq => nonzero w i (by linarith only [eq])) h

theorem next {i : ℤ} (p : 2 ≤ w) (r : right w i) :
    wall w (i+1) ∧ ¬ right w (i+1) := by
  have t : (0:ℤ) < w := by omega
  unfold right at r
  have e : (i+1)%(w:ℤ) = 0 := by
    rw [Int.add_emod,Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) (by omega : (1:ℤ)<w),
      r,sub_add_cancel,Int.emod_self]
  exact ⟨Or.inl e,by unfold right; omega⟩

end Dipolar.WallProfile
