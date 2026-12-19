module

public import Dipolar.ImageSum

/-!
# Equation (1.2) of Fermi and Giuliani

The torus has side n+1. From side three onward the four neighbours
of a site are distinct. The interaction at zero displacement is defined
as zero and the constant-spin contribution is subtracted in both sums.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.SpectralLaw Dipolar.Stationary
open Dipolar.TiledSquare Dipolar.PeriodicEnergy Dipolar.OpenHamiltonian
open Dipolar.ImageSum Dipolar.Corners

namespace Dipolar.TorusHamiltonian

def neighbours (n : ℕ) (i : Site) := bonds.image (fun a => wrap n (a+i))
def exchangePairs (n : ℕ) (x : Config) :=
  ∑ i ∈ box n, ∑ j ∈ neighbours n i, (spin i x * spin j x - 1)
def dipolePairs (n : ℕ) (x : Config) :=
  ∑ i ∈ box n, ∑ j ∈ box n, ∑' m, interaction (offset n i j m) * (spin i x * spin j x - 1)
def hamiltonian (n : ℕ) (J : ℝ) (x : Config) :=
  -(J/2)*exchangePairs n x + dipolePairs n x / 2

variable {n : ℕ}

theorem neighbour {a : Site} (e : a ∈ bonds) :
    -1 ≤ a.1 ∧ a.1 ≤ 1 ∧ -1 ≤ a.2 ∧ a.2 ≤ 1 := by
  simp only [bonds,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl|rfl <;> norm_num [east,north]

theorem distinct (w : 2 ≤ n) (i : Site) : Set.InjOn (fun a => wrap n (a+i)) ↑bonds := by
  intro a u b v h
  have e := neighbour u
  have f := neighbour v
  have same {x y c : ℤ} (p : -1 ≤ x) (q : x ≤ 1) (s : -1 ≤ y) (t : y ≤ 1)
      (r : (x+c) % ((n:ℤ)+1) = (y+c) % ((n:ℤ)+1)) : x = y := by
    have d : x ≡ y [ZMOD (n:ℤ)+1] := Int.ModEq.add_right_cancel' c r
    have k := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp d) (by omega)
    omega
  exact Prod.ext (same e.1 e.2.1 f.1 f.2.1 (c:=i.1) (congrArg Prod.fst h))
    (same e.2.2.1 e.2.2.2 f.2.2.1 f.2.2.2 (c:=i.2) (congrArg Prod.snd h))

theorem links (w : 2 ≤ n) (x : Config) (J : ℝ) (i : Site) :
    (∑' a, exchange J a * relative n x i a) =
      J * ∑ j ∈ neighbours n i, (spin i x * spin j x - 1) := by
  rw [tsum_eq_sum (s:=bonds) (fun a h => by simp [exchange,h]),neighbours,
    sum_image (distinct w i),mul_sum]
  apply sum_congr rfl
  intro a t
  rw [exchange,ite_eq_left t]
  rfl

theorem identify (w : 2 ≤ n) (x : Config) (J : ℝ) :
    hamiltonian n J x = H n J x := by
  have g (i : Site) : (∑' a, coupling J a * relative n x i a) =
      (∑ j ∈ box n, ∑' m, interaction (offset n i j m)*(spin i x*spin j x-1)) -
      J * ∑ j ∈ neighbours n i, (spin i x * spin j x - 1) := by
    simp only [coupling,sub_mul]
    rw [(summable_cost PlaneKernel.summable n x i).tsum_sub
      (summable_cost (exchange_sum J) n x i),ImageSum.series,links w]
  unfold hamiltonian exchangePairs dipolePairs H
  simp_rw [g]
  rw [sum_sub_distrib,← mul_sum]
  ring

theorem shift_constant (J : ℝ) : aligned J = StripeEnergy.constant J := by
  have e : (∑' a, exchange J a) = 4*J := by
    rw [tsum_eq_sum (s:=bonds) (fun a h => by simp [exchange,h])]
    calc
      _ = ∑ _ ∈ bonds, J := sum_congr rfl fun a e => ite_eq_left e
      _ = _ := by rw [sum_const,show bonds.card = 4 by decide,nsmul_eq_mul];norm_num
  unfold aligned coupling StripeEnergy.constant
  rw [PlaneKernel.summable.tsum_sub (exchange_sum J),e]
  ring

end Dipolar.TorusHamiltonian
