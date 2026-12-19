module

public import Dipolar.Accumulation

/-!
# A diagonal test for a square of width-one stripes

When all elementary squares are balanced, their horizontal bond
types are constant along columns, and their vertical bond types
are constant along rows. Testing just the diagonal plaquettes
therefore suffices to detect a seam anywhere in the square.
-/

@[expose] public section
noncomputable section
open Dipolar.Stationary Dipolar.BlockTest Dipolar.SpectralLaw
open Dipolar.PatternTable Dipolar.Accumulation
open Dipolar.Corners (east north total penalty)
open Dipolar.Moments (threshold)
open Dipolar.PlaneKernel (Site)

namespace Dipolar.DiagonalTest

abbrev pt (i j : ℕ) : Site := (i,j)
def H (x : Config) (i j : ℕ) := x (pt i j) = x (pt (i+1) j)
def V (x : Config) (i j : ℕ) := x (pt i j) = x (pt i (j+1))
def clean (n : ℕ) (x : Config) :=
  ∀ i < n, ∀ j < n, total (shift (pt i j) x) = 0
def toll (x : Config) := slope x + penalty x

variable {n i j : ℕ} {x : Config}

theorem price (x : Config) :
    0 ≤ toll x ∧ (total x ≠ 0 → 1 ≤ penalty x) ∧
    (x 0 ≠ x east → x 0 ≠ x north → 1 ≤ toll x) := by
  unfold toll Accumulation.slope Corners.penalty total spin
  cases x 0 <;> cases x east <;> cases x north <;> cases x (east+north) <;> norm_num

theorem geometry (c : clean n x) (a : i < n) (b : j < n) :
    (H x i j ↔ H x i (j+1)) ∧ (V x i j ↔ V x (i+1) j) ∧
      (H x i j → ¬ V x i j) := by
  have z := c i a j b
  simp only [total,spin,shift_apply,zero_add,pt,east,north,Prod.mk_add_mk,
    zero_add,add_comm (1:ℤ)] at z
  simp only [H,V,pt,Nat.cast_add,Nat.cast_one]
  split_ifs at z <;> simp_all only [Bool.not_eq_true] <;> norm_num at *

theorem along_col (c : clean n x) (a : i < n) (b : j ≤ n) :
    H x i j ↔ H x i 0 := by
  induction j with
  | zero => rfl
  | succ j u =>
    exact (geometry c a (by omega : j < n)).1.symm.trans (u (by omega))

theorem along_row (c : clean n x) (a : i ≤ n) (b : j < n) :
    V x i j ↔ V x 0 j := by
  induction i with
  | zero => rfl
  | succ i u =>
    exact (geometry c (by omega : i < n) b).2.1.symm.trans (u (by omega))

theorem diagonal (c : clean n x) (t : ∀ i < n, toll (shift (pt i i) x) < 1) :
    (∀ i < n, ∀ j ≤ n, H x i j) ∨ (∀ j < n, ∀ i ≤ n, V x i j) := by
  by_cases p : ∃ i < n, H x i 0
  · obtain ⟨a,b,u⟩ := p
    left
    intro i h j q
    have r : ¬ V x i i := by
      intro e
      have d := (along_row c b.le h).mpr ((along_row c h.le h).mp e)
      exact (geometry c b h).2.2 ((along_col c b h.le).mpr u) d
    have v : H x i i := by
      by_contra s
      refine (t i h).not_ge ((price _).2.2 ?_ ?_)
      · simpa [shift_apply,H,pt,east,add_comm] using s
      · simpa [shift_apply,V,pt,north,add_comm] using r
    exact (along_col c h q).mpr ((along_col c h h.le).mp v)
  · right
    intro j h i q
    have r : ¬ H x j j := fun e => p ⟨j,h,(along_col c h h.le).mp e⟩
    have v : V x j j := by
      by_contra s
      refine (t j h).not_ge ((price _).2.2 ?_ ?_)
      · simpa [shift_apply,H,pt,east,add_comm] using r
      · simpa [shift_apply,V,pt,north,add_comm] using s
    exact (along_row c q h).mpr ((along_row c h.le h).mp v)

theorem axis {v : Bool}
    (h : ∀ i < n, x (AxialSum.along v i) ≠ x (AxialSum.along v (i+1))) :
    ∃ y, listed threshold y ∧ StripeGeometry.profile v y ∧
      ∀ i ≤ n, x (AxialSum.along v i) = y (AxialSum.along v i) := by
  let p : 0 < (1:ℕ) := one_pos
  let k : Board.Phase 1 := (UniformRun.first p,x 0)
  let y := StripeGeometry.sample p v k
  refine ⟨y,GroundStates.accumulation.symm ▸ ⟨p,v,k,rfl⟩,StripeGeometry.patterned p v k,?_⟩
  intro i u
  induction i with
  | zero =>
    simp only [y,StripeGeometry.sample,StripeGeometry.coord_along,Nat.cast_zero,zpow_zero,
      Equiv.Perm.one_apply,k]
    cases v <;> rfl
  | succ i ih =>
    have b := h i (by omega)
    have a := StripeGeometry.anti p v k (AxialSum.along v i)
    change spin _ y = -spin _ y at a
    have e : AxialSum.along v i + AxialSum.along v (1:ℕ) = AxialSum.along v ((i:ℤ)+1) := by
      cases v <;> simp [AxialSum.along]
    rw [e,spin,spin,← ih (by omega)] at a
    rw [Nat.cast_succ]
    split_ifs at a <;> norm_num at * <;> simp_all

theorem match_square (p : 0 < n) (c : clean n x) (t : ∀ i < n, toll (shift (pt i i) x) < 1) :
    x ∉ bad (listed threshold) (box n) := by
  intro z
  rcases diagonal c t with h|h
  · have a (i : ℕ) (u : i < n) : ¬ V x 0 i := (geometry c p u).2.2 (h 0 p i u.le)
    obtain ⟨y,k,v,l⟩ := axis (v:=true) (x:=x) (n:=n) (fun i u => by
      simpa [V,pt,AxialSum.along] using a i u)
    have e (i j : ℕ) (b : i ≤ n) (d : j ≤ n) : x (pt i j) = x (pt 0 j) := by
      induction i with
      | zero => rfl
      | succ i s => exact (h i (by omega) j d).symm.trans (s (by omega))
    obtain ⟨⟨i,j⟩,b,f⟩ := z y k
    simp only [box,SpectralLaw.interval,Finset.mem_product,Finset.mem_Icc] at b
    apply f
    have u := (e i.toNat j.toNat (by omega) (by omega)).trans (by
      simpa [pt,AxialSum.along] using l j.toNat (by omega) :
        x (pt 0 j.toNat) = y (AxialSum.along true j.toNat))
    rw [v (i,j)]
    simpa only [pt,Board.coord,ite_true,Bool.false_eq_true,ite_false,Int.toNat_of_nonneg b.1.1,Int.toNat_of_nonneg b.2.1] using u
  · have a (i : ℕ) (u : i < n) : ¬ H x i 0 := fun e => (geometry c u p).2.2 e (h 0 p i u.le)
    obtain ⟨y,k,v,l⟩ := axis (v:=false) (x:=x) (n:=n) (fun i u => by
      simpa [H,pt,AxialSum.along] using a i u)
    have e (i j : ℕ) (b : i ≤ n) (d : j ≤ n) : x (pt i j) = x (pt i 0) := by
      induction j with
      | zero => rfl
      | succ j s => exact (h j (by omega) i b).symm.trans (s (by omega))
    obtain ⟨⟨i,j⟩,b,f⟩ := z y k
    simp only [box,SpectralLaw.interval,Finset.mem_product,Finset.mem_Icc] at b
    apply f
    have u := (e i.toNat j.toNat (by omega) (by omega)).trans (by
      simpa [pt,AxialSum.along] using l i.toNat (by omega) :
        x (pt i.toNat 0) = y (AxialSum.along false i.toNat))
    rw [v (i,j)]
    simpa only [pt,Board.coord,ite_true,Bool.false_eq_true,ite_false,Int.toNat_of_nonneg b.1.1,Int.toNat_of_nonneg b.2.1] using u

end Dipolar.DiagonalTest
