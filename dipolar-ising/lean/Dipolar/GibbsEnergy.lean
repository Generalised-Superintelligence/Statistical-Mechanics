module

public import Dipolar.FiniteChange
public import Thermal.Polarization
public import Thermal.SquareSignal

/-!
# One Hamiltonian for the ground states and the Gibbs specification

The two coordinate systems use opposite Boolean labels. We preserve the
physical spins and transport the exact finite change, including the
infinite exterior. Each pair entirely in the box is counted once.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.OpenHamiltonian
open Thermal.SquareSignal
open Thermal.Specification (dipolar energy)

namespace Dipolar.GibbsEnergy

def point : Plane ≃+ Site where
  toFun i := (i 0, i 1)
  invFun a := ![a.1,a.2]
  left_inv i := by ext j; fin_cases j <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def config (x : State) : Config := fun a => !x (point.symm a)
def sites (A : Finset Plane) := A.map point.toEquiv.toEmbedding

theorem sign (i : Plane) (x : State) :
    spin (point i) (config x) = Thermal.Cuts.sign x i := by
  simp only [spin,config,AddEquiv.symm_apply_apply,Thermal.Cuts.sign]
  cases x i <;> rfl

theorem kernel (J : ℝ) (i : Plane) :
    Thermal.Grid.physical 2 3 J i = coupling J (point i) := by
  have r : 0 ≤ Thermal.Grid.rad i := norm_nonneg _
  have a : radiusSq (point i) = Thermal.Grid.rad i ^ 2 := (rad_sq i).symm
  have b : radiusSq (point i) = 1 ↔ Thermal.Grid.rad i = 1 := by
    rw [a]
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; norm_num
  simp only [Thermal.Grid.physical,formula,b]
  change _ = radiusSq (point i) ^ (-(3/2:ℝ)) - _
  rw [a,← Real.rpow_natCast_mul r]
  norm_num

theorem reflection (J : ℝ) (a : Site) : coupling J (-a) = coupling J a := by
  simp [formula,radiusSq]
  rfl

theorem transport {A : Finset Plane} {x y : State} (same : ∀ j ∉ A, y j = x j) :
    FiniteChange.Agrees (sites A) (config x) (config y) := by
  intro i hi
  have e : point.symm i ∉ A := by
    intro h
    exact hi (mem_map.mpr ⟨_,h,point.apply_symm_apply i⟩)
  simp [config,same _ e]

private theorem field_sum (J : ℝ) (z : Config) (i : Site) (d : ℝ) :
    Summable fun a => coupling J a * d * spin (a+i) z := by
  apply ((coupling_sum J).mul_right d).norm.of_norm_bounded
  intro a
  cases h : z (a+i) <;> simp [spin,h]

theorem one_row (J : ℝ) (x y : State) (i : Plane) :
    (∑' j, Thermal.Polarization.term (dipolar J) x y i j) =
    ∑' a, coupling J a * FiniteChange.term (config x) (config y) (point i) a := by
  let d := spin (point i) (config y) - spin (point i) (config x)
  let g (z : Config) (a : Site) := coupling J a * d * spin (a + point i) z
  have s (z : Config) : Summable (g z) := field_sum _ _ _ _
  have t : Summable fun a => g (config x) (-a) :=
    (Equiv.neg Site).summable_iff.mpr (s _)
  let e := (Equiv.addRight (point i)).trans point.symm.toEquiv
  calc
    _ = ∑' a, (g (config y) a + g (config x) a) := by
      rw [← e.tsum_eq]
      apply tsum_congr
      intro a
      have p : point (e a) = a + point i := point.apply_symm_apply _
      have k : point (i - e a) = -a := by rw [map_sub,p]; abel
      simp only [Thermal.Polarization.term,dipolar,kernel,k,reflection,← sign,p,g,d]
      ring
    _ = ∑' a, (g (config y) a + g (config x) (-a)) := by
      rw [(s _).tsum_add (s _),(s _).tsum_add t]
      exact congrArg (_ + ·) ((Equiv.neg Site).tsum_eq (g (config x))).symm
    _ = _ := by
      apply tsum_congr
      intro a
      unfold g d FiniteChange.term
      rw [reflection]
      ring

theorem difference (J : ℝ) {A : Finset Plane} {x y : State}
    (same : ∀ j ∉ A, y j = x j) :
    energy (dipolar J) A y - energy (dipolar J) A x =
    FiniteChange.difference J (sites A) (config x) (config y) := by
  have s (i : Plane) (_ : i ∈ A) :
      Summable fun a => coupling J a * FiniteChange.term (config x) (config y) (point i) a := by
    simpa only [FiniteChange.loss,sum_singleton] using
      FiniteChange.converges J {point i} (config x) (config y)
  rw [Thermal.Polarization.change _ same,FiniteChange.difference]
  simp only [one_row]
  rw [← Summable.tsum_finsetSum s]
  congr 1
  apply tsum_congr
  intro a
  simp only [FiniteChange.loss,sites,sum_map,Equiv.toEmbedding_apply,
    AddEquiv.toEquiv_eq_coe,AddEquiv.coe_toEquiv,mul_sum]

end Dipolar.GibbsEnergy
