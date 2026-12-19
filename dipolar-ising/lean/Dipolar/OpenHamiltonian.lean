module

public import Dipolar.OpenPairs

/-!
# From finite pairs to displacements

The open-square Hamiltonian counts each unordered pair once. The zero
displacement has zero coupling, so the diagonal can be left in the two
finite sums. This file identifies their normalized value with the
absolutely convergent displacement series.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter Topology
open Dipolar.PlaneKernel Dipolar.SpectralLaw Dipolar.Corners Dipolar.Stationary
open Dipolar.TiledSquare Dipolar.OpenPairs Dipolar.PlaneEnergy

namespace Dipolar.OpenHamiltonian

def bonds : Finset Site := {east,-east,north,-north}
def exchange (J : ℝ) (a : Site) := if a ∈ bonds then J else 0
def coupling (J : ℝ) (a : Site) := interaction a - exchange J a
def hamiltonian (n : ℕ) (x : Config) (J B : ℝ) :=
  (∑ i ∈ box n, ∑ j ∈ box n, coupling J (j-i) * (spin i x * spin j x)) / 2 -
    B * ∑ i ∈ box n, spin i x
def density (n : ℕ) (x : Config) (J B : ℝ) := hamiltonian n x J B / area n

theorem nearest (a : Site) : a ∈ bonds ↔ radiusSq a = 1 := by
  rcases a with ⟨i,j⟩
  constructor
  · simp only [bonds,Finset.mem_insert,Finset.mem_singleton]
    rintro (h|h|h|h) <;> rw [h] <;> norm_num [radiusSq,east,north]
  · intro h
    change (i:ℝ)^2 + (j:ℝ)^2 = 1 at h
    have hi : (-1:ℤ) ≤ i ∧ i ≤ 1 := by
      have a : (-1:ℝ) ≤ i := by nlinarith [sq_nonneg (j:ℝ)]
      have b : (i:ℝ) ≤ 1 := by nlinarith [sq_nonneg (j:ℝ)]
      exact_mod_cast And.intro a b
    have hj : (-1:ℤ) ≤ j ∧ j ≤ 1 := by
      have a : (-1:ℝ) ≤ j := by nlinarith [sq_nonneg (i:ℝ)]
      have b : (j:ℝ) ≤ 1 := by nlinarith [sq_nonneg (i:ℝ)]
      exact_mod_cast And.intro a b
    obtain ⟨i₀,i₁⟩ := hi
    obtain ⟨j₀,j₁⟩ := hj
    interval_cases i <;> interval_cases j <;> first | decide | norm_num at h

theorem origin (J : ℝ) : coupling J 0 = 0 := by
  change coupling J (0,0) = 0
  rw [coupling,PlaneKernel.origin,exchange,ite_eq_right (by decide : ((0,0):Site) ∉ bonds),sub_zero]

theorem formula (J : ℝ) (a : Site) : coupling J a =
    ((a.1:ℝ)^2+(a.2:ℝ)^2)^(-(3/2:ℝ)) - if radiusSq a = 1 then J else 0 := by
  unfold coupling exchange
  by_cases e : a ∈ bonds
  · rw [ite_eq_left e,ite_eq_left ((nearest a).mp e)]; rfl
  · rw [ite_eq_right e,ite_eq_right (mt (nearest a).mpr e)]; rfl

theorem exchange_sum (J : ℝ) : Summable (exchange J) :=
  summable_of_ne_finset_zero (s := bonds) fun _ h => ite_eq_right h

theorem coupling_sum (J : ℝ) : Summable (coupling J) :=
  PlaneKernel.summable.sub (exchange_sum J)

theorem weighted {w f : Site → ℝ} (s : Summable w) (h : ∀ a, ‖f a‖ ≤ 1) :
    Summable (fun a => w a * f a) := by
  apply s.norm.of_norm_bounded
  intro a
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h a)

theorem series {μ : Measure Config} [IsProbabilityMeasure μ] (inv : Invariant μ) (J B : ℝ) :
    energy μ J B = (∑' a, coupling J a * pair μ a) / 2 - B * magnetization μ := by
  have u := SpectralGap.bound_one (correlation inv)
  have e : (∑' a, exchange J a * pair μ a) = 2*J * (pair μ east + pair μ north) := by
    rw [tsum_eq_sum (s := bonds) (fun a h => by simp [exchange,h])]
    simp only [bonds,Finset.sum_insert (by decide : east ∉ ({-east,north,-north}:Finset Site)),
      Finset.sum_insert (by decide : -east ∉ ({north,-north}:Finset Site)),
      Finset.sum_insert (by decide : north ∉ ({-north}:Finset Site)),Finset.sum_singleton,
      exchange,Finset.mem_insert,Finset.mem_singleton,eq_self,or_true,true_or,ite_true,
      Stationary.even inv]
    ring
  simp only [coupling,sub_mul]
  rw [(weighted PlaneKernel.summable u).tsum_sub (weighted (exchange_sum J) u),e,energy,bulk]
  unfold east north
  ring

theorem finite (n : ℕ) (x : Config) (J : ℝ) (i : Site) :
    (∑' a, coupling J a * (if a+i ∈ box n then spin i x * spin (a+i) x else 0)) =
      ∑ j ∈ box n, coupling J (j-i) * (spin i x * spin j x) := by
  let f := fun j : Site => if j ∈ box n then coupling J (j-i) * (spin i x * spin j x) else 0
  have s := (Equiv.addRight i).tsum_eq f
  rw [tsum_eq_sum (s := box n) (f := f) (fun j h => ite_eq_right h)] at s
  have h (a : Site) : f (Equiv.addRight i a) =
      coupling J a * (if a+i ∈ box n then spin i x * spin (a+i) x else 0) := by
    simp only [f,Equiv.coe_addRight,add_sub_cancel_right,mul_ite,mul_zero]
  simp_rw [h] at s
  rw [s]
  exact Finset.sum_congr rfl fun _ h => ite_eq_left h

theorem open_series (n : ℕ) (x : Config) (J B : ℝ) :
    density n x J B = (∑' a, coupling J a * openPair n x a) / 2 - B * sampleMean n x := by
  have r (i : Site) : Summable (fun a =>
      coupling J a * (if a+i ∈ box n then spin i x * spin (a+i) x else 0)) := by
    apply weighted (coupling_sum J)
    intro a
    split
    · rw [norm_mul,spin_norm,spin_norm,one_mul]
    · simp
  unfold density hamiltonian sampleMean openPair
  simp only [← mul_div_assoc,Finset.mul_sum]
  rw [tsum_div_const,Summable.tsum_finsetSum (fun i _ => r i)]
  simp_rw [finite]
  ring

end Dipolar.OpenHamiltonian
