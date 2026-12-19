module

public import Dipolar.SpinTable

/-!
# Centered squares under an arbitrary lattice isometry

The unit square is the closed Euclidean ball of squared radius
two on the lattice. All subsequent squares are obtained by taking
the same neighborhood repeatedly.
-/

@[expose] public section
noncomputable section
open Finset Filter Dipolar.PlaneKernel Dipolar.GibbsEnergy Dipolar.SpinWindow
open Thermal.SquareSignal Thermal.Grid
namespace Dipolar.CenteredSquares

def region (p : Plane) (n : ℕ) : Finset Dipolar.PlaneKernel.Site :=
  Icc (p 0 - (n:ℤ)) (p 0 + (n:ℤ)) ×ˢ Icc (p 1 - (n:ℤ)) (p 1 + (n:ℤ))

def near (n : ℕ) (i j : Plane) := point j - point i ∈ square n

def Isometry (e : Plane ≃ Plane) := ∀ i j, rad (e i - e j) = rad (i-j)

variable {n : ℕ} {p i j : Plane} {e : Plane ≃ Plane}

theorem mem (p i : Plane) (n : ℕ) : point i ∈ region p n ↔ near n p i := by
  simp only [region,mem_product,mem_Icc,near,SpinWindow.inside,Prod.fst_sub,Prod.snd_sub,
    show ∀ x, (point x).1 = x 0 from fun _ => rfl,show ∀ x, (point x).2 = x 1 from fun _ => rfl]
  omega

theorem closed (p : Plane) (n : ℕ) : FullCells.closed (region p n) := by
  intro i h
  obtain ⟨u,v⟩ := mem_product.mp h
  obtain ⟨a,b,f⟩ := mem_image.mp u
  obtain ⟨c,d,g⟩ := mem_image.mp v
  exact mem_product.mpr ⟨f ▸ (mem_product.mp b).1,g ▸ (mem_product.mp d).2⟩

theorem grows (p : Plane) (i : Dipolar.PlaneKernel.Site) : ∀ᶠ n in atTop, i ∈ region p n := by
  filter_upwards [eventually_ge_atTop ((i.1 - p 0).natAbs + (i.2 - p 1).natAbs)] with n h
  simp only [region,mem_product,mem_Icc]
  omega

theorem covers (p : Plane) (S : Finset Dipolar.PlaneKernel.Site) :
    ∀ᶠ n in atTop, S ⊆ region p n := by
  exact (eventually_all_finset S).mpr fun i _ => grows p i

theorem at_zero : near 0 i j ↔ i = j := by
  simp only [near,SpinWindow.inside,Nat.cast_zero,neg_zero,Prod.fst_sub,Prod.snd_sub]
  constructor
  · intro h
    exact point.injective (Prod.ext (by omega) (by omega))
  · rintro rfl
    omega

theorem at_one : near 1 i j ↔ rad (j-i)^2 ≤ 2 := by
  rw [near,SpinWindow.inside,rad_sq]
  have z : ((j-i) 0 : ℝ)^2 + ((j-i) 1 : ℝ)^2 ≤ 2 ↔
      ((point j).1 - (point i).1)^2 + ((point j).2 - (point i).2)^2 ≤ (2:ℤ) := by
    change ((j-i) 0 : ℝ)^2 + ((j-i) 1 : ℝ)^2 ≤ 2 ↔
      ((j-i) 0)^2 + ((j-i) 1)^2 ≤ (2:ℤ)
    norm_cast
  rw [z,Prod.fst_sub,Prod.snd_sub,Nat.cast_one]
  generalize (point j).1 - (point i).1 = a
  generalize (point j).2 - (point i).2 = b
  constructor
  · rintro ⟨⟨u,v⟩,⟨s,t⟩⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr u),
      mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr s)]
  · intro h
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> by_contra! bad
    · have : a ≤ -2 := by omega
      nlinarith [sq_nonneg b]
    · have : 2 ≤ a := by omega
      nlinarith [sq_nonneg b]
    · have : b ≤ -2 := by omega
      nlinarith [sq_nonneg a]
    · have : 2 ≤ b := by omega
      nlinarith [sq_nonneg a]

theorem step : near (n+1) i j ↔ ∃ k, near n i k ∧ near 1 k j := by
  simp only [near,SpinWindow.inside,Prod.fst_sub,Prod.snd_sub]
  constructor
  · intro y
    let x : Dipolar.PlaneKernel.Site := (max ((point i).1-n) (min (point j).1 ((point i).1+n)),
      max ((point i).2-n) (min (point j).2 ((point i).2+n)))
    refine ⟨point.symm x,?_⟩
    simp only [point.apply_symm_apply,x]
    omega
  · rintro ⟨k,u,v⟩
    omega

theorem back (p : Isometry e) : Isometry e.symm := by
  intro i j
  simpa only [Equiv.apply_symm_apply] using (p (e.symm i) (e.symm j)).symm

theorem preserve (a : Isometry e) (n : ℕ) (i j : Plane) :
    near n (e i) (e j) ↔ near n i j := by
  induction n generalizing i j with
  | zero => rw [at_zero,at_zero,e.injective.eq_iff]
  | succ n ih =>
    rw [step,step]
    constructor
    · rintro ⟨k,h,t⟩
      obtain ⟨l,rfl⟩ := e.surjective k
      exact ⟨l,(ih _ _).mp h,by rwa [at_one,a,← at_one] at t⟩
    · rintro ⟨l,h,t⟩
      exact ⟨e l,(ih _ _).mpr h,by rwa [at_one,a,← at_one]⟩

theorem transport (a : Isometry e) (p : Plane) (n : ℕ) :
    SpinTable.plane (region (e p) n) = (SpinTable.plane (region p n)).map e.toEmbedding := by
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [SpinTable.plane_mem,mem,preserve a]
  change _ ↔ e.toEmbedding j ∈ _
  rw [Finset.mem_map',SpinTable.plane_mem,mem]

def move (e : Plane ≃ Plane) (x : State) : State := fun i => x (e.symm i)

theorem undo (e : Plane ≃ Plane) (x : State) : move e.symm (move e x) = x := by
  ext i
  simp [move]

theorem inject (e : Plane ≃ Plane) : Function.Injective (move e) :=
  Function.LeftInverse.injective (undo e)

theorem keep {q : State} (u : ∀ i, q (e i) = q i) : move e q = q := by
  ext i
  exact (u (e.symm i)).symm.trans (by rw [e.apply_symm_apply])

open Thermal.Specification

variable (R : Exponent)

theorem bond_eq (a : Isometry e) (J : ℝ) (x : State) (i j : Plane) :
    bond (R.potential J) (move e x) (e i) (e j) = bond (R.potential J) x i j := by
  simp only [bond,Exponent.potential,Thermal.WeakLimit.inversePower,physical,a i j,Thermal.Cuts.sign,move,Equiv.symm_apply_apply]

theorem row_eq (a : Isometry e) (J : ℝ) (x : State) (i : Plane) :
    row (R.potential J) (e i) (move e x) = row (R.potential J) i x := by
  rw [Thermal.Specification.row,← e.tsum_eq]
  exact tsum_congr fun j => bond_eq R a J x i j

theorem energy_eq (a : Isometry e) (J : ℝ) (x : State) (p : Plane) (n : ℕ) :
    energy (R.potential J) (SpinTable.plane (region (e p) n)) (move e x) =
      energy (R.potential J) (SpinTable.plane (region p n)) x := by
  simp only [energy,transport a,sum_map,Equiv.toEmbedding_apply,row_eq R a,bond_eq R a]

end Dipolar.CenteredSquares
