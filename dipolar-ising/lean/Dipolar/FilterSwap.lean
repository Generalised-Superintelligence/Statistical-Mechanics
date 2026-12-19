module

public import Dipolar.MaskDecay
public import Dipolar.FilteredPairs

/-!
# Moving the finite average from the kernel to the spins

The adjoint identity is proved on the full lattice against bounded
pair losses. Together with the cubic moment estimate it splits the
physical energy into a local exchange term and two convergent series.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.OpenHamiltonian
open Dipolar.FiniteChange Dipolar.FiniteFilter Dipolar.MaskDecay Dipolar.LatticeDecay

namespace Dipolar.FilterSwap

variable {S F : Finset Site} {x y : Config}

theorem weighted {g : Kernel} (p : Summable g) (F : Finset Site) (x y : Config) (v : Site) :
    Summable (fun a => g a * loss F x y (a+v)) :=
  (p.norm.mul_right (F.card * (4:ℝ))).of_norm_bounded (fun a => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (FiniteChange.bound ..) (norm_nonneg _))

theorem rest_sum (u : S.Nonempty) : Summable (rest S) := by
  refine (cubic u).of_norm_bounded ?_
  intro a
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (one a))

theorem swap (S F : Finset Site) (x y : Config) {g : Kernel} (p : Summable g) :
    HasSum (fun a => average S g a * loss F x y a)
      (∑' a, g a * average S (loss F x y) a) := by
  let f := fun (j : Site × Site) a => g a * loss F x y (a+(j.1-j.2))
  let r := fun (j : Site × Site) a => g (a+(j.1-j.2)) * loss F x y a
  have hf (j) : Summable (f j) := weighted p F x y _
  have hr (j : Site × Site) : HasSum (r j) (∑' a, f (j.2,j.1) a) := by
    have e : r j = f (j.2,j.1) ∘ Equiv.addRight (j.1-j.2) := by
      ext a
      change g _ * _ = g (a+(j.1-j.2)) * loss F x y (a+(j.1-j.2)+(j.2-j.1))
      rw [show a+(j.1-j.2)+(j.2-j.1) = a by abel]
    rw [e]
    exact (Equiv.addRight _).hasSum_iff.mpr (hf _).hasSum
  have a := (hasSum_sum (s := S ×ˢ S) (fun j _ => hr j)).div_const ((S.card:ℝ)^2)
  have b := (hasSum_sum (s := S ×ˢ S) (fun j _ => (hf j).hasSum)).div_const ((S.card:ℝ)^2)
  have e : (∑ j ∈ S ×ˢ S, ∑' a, f (j.2,j.1) a) = ∑ j ∈ S ×ˢ S, ∑' a, f j a := by
    rw [sum_product,sum_product,sum_comm]
  rw [e,← b.tsum_eq] at a
  simpa only [average,div_mul_eq_mul_div,← mul_div_assoc,Finset.sum_mul,Finset.mul_sum,f,r] using a

theorem box_sum (S F : Finset Site) (x y : Config) {g : Kernel} (p : Summable g) :
    Summable fun a => g a * average S (loss F x y) a := by
  simp only [average,← mul_div_assoc,Finset.mul_sum]
  exact (summable_sum fun i _ => weighted p F x y _).div_const _

def localExchange (J : ℝ) (f : Kernel) := ∑ a ∈ bonds, J * f a

theorem identity (u : S.Nonempty) (F : Finset Site) (x y : Config) (J : ℝ) :
    2 * difference J F x y =
      (∑' a, effective S a * average S (loss F x y) a) +
      (∑' a, rest S a * loss F x y a) - localExchange J (loss F x y) := by
  have a := swap S F x y (effective_sum S)
  have b : Summable fun a => rest S a * loss F x y a := by
    simpa only [add_zero] using weighted (rest_sum u) F x y 0
  have e : HasSum (fun a => exchange J a * loss F x y a) (localExchange J (loss F x y)) := by
    have r : localExchange J (loss F x y) = ∑ a ∈ bonds, exchange J a * loss F x y a :=
      sum_congr rfl (fun i h => by rw [exchange,ite_eq_left h])
    rw [r]
    exact hasSum_sum_of_ne_finset_zero fun i h => by simp [exchange,h]
  rw [FiniteChange.difference,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have d (a : Site) : coupling J a * loss F x y a =
      average S (effective S) a * loss F x y a + rest S a * loss F x y a -
        exchange J a * loss F x y a := by
    rw [coupling,decomposition S a,sub_mul,add_mul]
  simp_rw [d]
  exact ((a.add b.hasSum).sub e).tsum_eq

end Dipolar.FilterSwap
