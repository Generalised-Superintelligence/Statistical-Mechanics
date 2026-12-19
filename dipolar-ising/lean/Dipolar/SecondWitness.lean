module

public import Dipolar.SecondOrientation

/-!
# Witnesses on the two exposed rows
-/

@[expose] public section
noncomputable section
open Real Dipolar.SecondPolynomial Dipolar.SecondData
open Finset MeasureTheory
open Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.Torus Dipolar.SpectralLaw Dipolar.FilterMoments Dipolar.Neighbours
open Dipolar.LocalTriangle (test planar localCost)
open Dipolar.OrdinaryWitness (corner)
open Dipolar.FirstBand (s)
open scoped Classical
open Dipolar.SecondPrice
open Dipolar.SecondOrientation
open Dipolar.OrdinaryTie (phase read)
open Dipolar.PatternTable (run)
open Dipolar.RectangleFlip (reversal)
open Dipolar.RunEnergy (expense)
namespace Dipolar.SecondWitness

def center (w : ℕ) : Layout where
  horizontal := (-1,0)
  vertical := (0,-1)
  origin a d e := if w = 2 then (-((a:ℤ)*d),-((a+2:ℤ)*e)) else 0

def budget (w : ℕ) : ℝ := if w = 2 then 2775 else 2275

variable {w : ℕ} {A : Finset Site} {y : Config} {i j d e : ℤ}

theorem same (p : 0 < w) (v : reversal (phase w) y A) (h : (i,j) ∉ A) :
    spin (i,j) y = run w i := by
  have t := not_ne_iff.mp (mt (v _).mp h)
  rw [← read p i j]
  simp only [spin,t]

theorem opposite (p : 0 < w) (v : reversal (phase w) y A) (h : (i,j) ∈ A) :
    spin (i,j) y = -run w i := by
  rw [ReversalEnergy.turn v h,read p]

theorem wall (i : ℤ) :
    run 2 (i+2) = -run 2 i ∧ run 2 (i-2) = -run 2 i ∧
      (run 2 (i-1) = -run 2 i ∨ run 2 (i+1) = -run 2 i) := by
  norm_num [run]
  split_ifs <;> norm_num <;> omega

theorem equal (x : Config) (u v : Site) (a : spin u x = spin 0 x) (b : spin v x = spin 0 x) :
    test 1 u v x = 4 := by rw [test,a,b,spin_sq];norm_num

theorem witness_two (v : reversal (phase 2) y A) (h : (i,j) ∈ A)
    (k : ∀ p ∈ A, -1 ≤ (p.2-j)*e) (r : e = 1 ∨ e = -1) :
    74 ≤ triangles (center 2) e (shift (i,j) y) := by
  have f {d : ℤ} (a : ℕ) (b : 1 ≤ a)
      (u : run 2 (i-a*d) = -run 2 i) (t : run 2 (i+2*d) = -run 2 i) :
      mono a d e (shift ((center 2).origin a d e) (shift (i,j) y)) = 4 := by
    have g (z m : ℤ) (l : (m-j)*e < -1) : spin (z,m) y = run 2 z :=
      same (by decide) v (fun f => not_le.mpr l (k (z,m) f))
    apply equal
    · simp only [center,ite_true,spin_shift,zero_add,Prod.mk_add_mk]
      rw [add_neg_cancel,add_neg_cancel,zero_add,zero_add,opposite (by decide) v h,
        g _ _ (by rcases r with rfl|rfl <;> nlinarith)]
      rw [← u]; congr 1; ring
    · simp only [center,ite_true,spin_shift,zero_add,Prod.mk_add_mk]
      rw [g _ _ (by rcases r with rfl|rfl <;> nlinarith),
        g _ _ (by rcases r with rfl|rfl <;> nlinarith)]
      rw [show ((a:ℤ)+2)*d+-(a*d)+i = i+2*d by ring,
        show -((a:ℤ)*d)+i = i-a*d by ring]
      exact t.trans u.symm
  obtain ⟨b,c,l⟩ := wall i
  have g : 4 ≤ side (center 2) 1 e (shift (i,j) y) := by
    unfold side
    rcases l with l|l
    · rw [f (d:=1) 1 le_rfl (by simpa using l) (by simpa using b)]
      exact le_add_of_nonneg_right (mono_nn ..)
    rw [f (d:=-1) 1 le_rfl (by simpa using l) (by simpa [sub_eq_add_neg] using c)]
    exact le_add_of_nonneg_left (mono_nn ..)
  have t : side (center 2) 2 e (shift (i,j) y) = 8 := by
    rw [side,f (d:=1) 2 (by decide) (by simpa using c) (by simpa using b),
      f (d:=-1) 2 (by decide) (by simpa using b) (by simpa [sub_eq_add_neg] using c)]
    norm_num
  unfold triangles
  linarith only [t,g]

theorem wall_three (i : ℤ) :
    run 3 (i+3) = -run 3 i ∧ run 3 (i-3) = -run 3 i ∧
      (run 3 (i+1) = -run 3 i ∨ run 3 (i-1) = -run 3 i ∨
        (run 3 (i+2) = -run 3 i ∧ run 3 (i+4) = -run 3 i ∧
         run 3 (i-2) = -run 3 i ∧ run 3 (i-4) = -run 3 i)) := by
  have f (a : ℤ) (h : (i+a)%6 < 3 ↔ ¬ i%6 < 3) : run 3 (i+a) = -run 3 i := by
    norm_num [run]
    split_ifs <;> norm_num <;> omega
  simp only [sub_eq_add_neg]
  refine ⟨f _ (by omega), f _ (by omega),?_⟩
  by_cases a : i%3 = 2
  · exact .inl (f _ (by omega))
  by_cases b : i%3 = 0
  · exact .inr (.inl (f _ (by omega)))
  exact .inr (.inr ⟨f _ (by omega),f _ (by omega),f _ (by omega),f _ (by omega)⟩)

theorem witness_three (v : reversal (phase 3) y A) (h : (i,j) ∈ A)
    (k : ∀ p ∈ A, p.2 ≤ j) :
    30 ≤ triangles (center 3) 1 (shift (i,j) y) := by
  have f {d : ℤ} (a : ℕ) (b : 1 ≤ a)
      (u : run 3 (i+a*d) = -run 3 i) (t : run 3 (i+(a+2:ℤ)*d) = -run 3 i) :
      mono a d 1 (shift ((center 3).origin a d 1) (shift (i,j) y)) = 4 := by
    have g (z m : ℤ) (l : j < m) : spin (z,m) y = run 3 z :=
      same (by decide) v (fun f => not_le.mpr l (k (z,m) f))
    apply equal
    · simp only [center,show (3:ℕ) ≠ 2 by decide,ite_false,shift_zero,spin_shift,zero_add,
        Prod.mk_add_mk,mul_one]
      rw [g _ _ (by omega),opposite (by decide) v h,add_comm];exact u
    · simp only [center,show (3:ℕ) ≠ 2 by decide,ite_false,shift_zero,spin_shift,zero_add,
        Prod.mk_add_mk,mul_one]
      rw [g _ _ (by omega),opposite (by decide) v h,add_comm];exact t
  obtain ⟨b,c,l⟩ := wall_three i
  unfold triangles
  rcases l with l|l|⟨m,n,p,q⟩
  · have t : 4 ≤ side (center 3) 1 1 (shift (i,j) y) := by
      rw [side,f (d:=1) 1 le_rfl (by norm_num;exact l) (by norm_num;exact b)]
      exact le_add_of_nonneg_right (mono_nn ..)
    linarith only [t,side_nn (center 3) 2 1 (shift (i,j) y)]
  · have t : 4 ≤ side (center 3) 1 1 (shift (i,j) y) := by
      rw [side,f (d:=-1) 1 le_rfl (by simpa [sub_eq_add_neg] using l)
        (by norm_num [sub_eq_add_neg] at c ⊢;exact c)]
      exact le_add_of_nonneg_left (mono_nn ..)
    linarith only [t,side_nn (center 3) 2 1 (shift (i,j) y)]
  · have t : 8 = side (center 3) 2 1 (shift (i,j) y) := by
      rw [side,f (d:=1) 2 (by decide) (by norm_num;exact m) (by norm_num;exact n),
        f (d:=-1) 2 (by decide) (by norm_num [sub_eq_add_neg] at p ⊢;exact p)
          (by norm_num [sub_eq_add_neg] at q ⊢;exact q)]
      norm_num
    linarith only [t,side_nn (center 3) 1 1 (shift (i,j) y)]

end Dipolar.SecondWitness
