module

public import Dipolar.Exponent

/-!
# Periodic energy and single-volume conditional energy for the same power law
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Dipolar.PlaneKernel Dipolar.Stationary Dipolar.OpenHamiltonian
open Dipolar.GibbsEnergy Dipolar.Corners Dipolar.OpenPairs
open Thermal.SquareSignal (Plane State)
open Thermal.Specification (energy)
namespace Dipolar.PowerGibbs

variable (P : Exponent)

theorem series {μ : Measure Config} [IsProbabilityMeasure μ] (inv : Invariant μ) (J : ℝ) :
    P.bulk (pair μ) J = (∑' a, P.coupling J a * pair μ a) / 2 := by
  have u := SpectralGap.bound_one (correlation inv)
  have e : (∑' a, exchange J a * pair μ a) = 2*J * (pair μ east + pair μ north) := by
    rw [tsum_eq_sum (s := bonds) (fun a h => by simp [exchange,h])]
    simp only [bonds,Finset.sum_insert (by decide : east ∉ ({-east,north,-north}:Finset Site)),
      Finset.sum_insert (by decide : -east ∉ ({north,-north}:Finset Site)),
      Finset.sum_insert (by decide : north ∉ ({-north}:Finset Site)),Finset.sum_singleton,
      exchange,Finset.mem_insert,Finset.mem_singleton,eq_self,or_true,true_or,ite_true,
      Stationary.even inv]
    ring
  simp only [Exponent.coupling,sub_mul]
  rw [(weighted P.summable u).tsum_sub (weighted (exchange_sum J) u),e,Exponent.bulk]
  unfold east north
  ring

private theorem field_sum (J : ℝ) (z : Config) (i : Site) (d : ℝ) :
    Summable fun a => P.coupling J a * d * spin (a+i) z := by
  apply ((P.coupling_sum J).mul_right d).norm.of_norm_bounded
  intro a
  cases h : z (a+i) <;> simp [spin,h]

theorem one_row (J : ℝ) (x y : State) (i : Plane) :
    (∑' j, Thermal.Polarization.term (P.potential J) x y i j) =
    ∑' a, P.coupling J a * FiniteChange.term (config x) (config y) (point i) a := by
  let d := spin (point i) (config y) - spin (point i) (config x)
  let g (z : Config) (a : Site) := P.coupling J a * d * spin (a + point i) z
  have s (z : Config) : Summable (g z) := field_sum P _ _ _ _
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
      simp only [Thermal.Polarization.term,Exponent.potential,Thermal.WeakLimit.inversePower,P.kernel,k,P.reflection,← sign,p,g,d]
      ring
    _ = ∑' a, (g (config y) a + g (config x) (-a)) := by
      rw [(s _).tsum_add (s _),(s _).tsum_add t]
      exact congrArg (_ + ·) ((Equiv.neg Site).tsum_eq (g (config x))).symm
    _ = _ := by
      apply tsum_congr
      intro a
      unfold g d FiniteChange.term
      rw [P.reflection]
      ring

theorem change (J : ℝ) {A : Finset Plane} {x y : State}
    (same : ∀ j ∉ A, y j = x j) :
    energy (P.potential J) A y - energy (P.potential J) A x =
    P.difference J (sites A) (config x) (config y) := by
  have s (i : Plane) (_ : i ∈ A) :
      Summable fun a => P.coupling J a * FiniteChange.term (config x) (config y) (point i) a := by
    simpa only [FiniteChange.loss,sum_singleton] using
      P.converges J {point i} (config x) (config y)
  rw [Thermal.Polarization.change _ same,Exponent.difference]
  simp only [one_row P]
  rw [← Summable.tsum_finsetSum s]
  congr 1
  apply tsum_congr
  intro a
  simp only [FiniteChange.loss,sites,sum_map,Equiv.toEmbedding_apply,
    AddEquiv.toEquiv_eq_coe,AddEquiv.coe_toEquiv,mul_sum]

end Dipolar.PowerGibbs
