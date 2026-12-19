module

public import Dipolar.NeutralStencil
public import Dipolar.PowerGibbs

/-!
# What remains of the filtered Hamiltonian on pure labels

On a neutral periodic law the slow channel is zero. Every signed
period difference vanishes, so the affine part of each period path
is exact. The resulting finite functional gives the physical energy
at every exchange, without rotating the cutoff.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.OpenHamiltonian
open Dipolar.FiniteFilter Dipolar.MaskDecay Dipolar.DefectCore Dipolar.PeriodPath
open Dipolar.TiledSquare Dipolar.DefectChannels

namespace Dipolar.PureKernel

variable (P : Exponent)

variable {n : ℕ} {S : Finset Site} {x : Config} {d : Kernel}

theorem swap (S : Finset Site) {g : Kernel} (p : Summable g) (h : ∀ a, ‖d a‖ ≤ 1) :
    HasSum (fun a => average S g a * d a) (∑' a, g a * average S d a) := by
  let f := fun (j : Site × Site) a => g a * d (a+(j.1-j.2))
  let r := fun (j : Site × Site) a => g (a+(j.1-j.2)) * d a
  have hf (j) : Summable (f j) := OpenHamiltonian.weighted p (fun a => h _)
  have hr (j : Site × Site) : HasSum (r j) (∑' a, f (j.2,j.1) a) := by
    have e : r j = f (j.2,j.1) ∘ Equiv.addRight (j.1-j.2) := by
      ext a
      change g _ * _ = g (a+(j.1-j.2)) * d (a+(j.1-j.2)+(j.2-j.1))
      rw [show a+(j.1-j.2)+(j.2-j.1) = a by abel]
    rw [e]
    exact (Equiv.addRight _).hasSum_iff.mpr (hf _).hasSum
  have a := (hasSum_sum (s := S ×ˢ S) (fun j _ => hr j)).div_const ((S.card:ℝ)^2)
  have b := (hasSum_sum (s := S ×ˢ S) (fun j _ => (hf j).hasSum)).div_const ((S.card:ℝ)^2)
  have e : (∑ j ∈ S ×ˢ S, ∑' a, f (j.2,j.1) a) = ∑ j ∈ S ×ˢ S, ∑' a, f j a := by
    rw [sum_product,sum_product,sum_comm]
  rw [e,← b.tsum_eq] at a
  simpa only [average,div_mul_eq_mul_div,← mul_div_assoc,Finset.sum_mul,Finset.mul_sum,f,r] using a

theorem constant (p : 0 < n) (r : ∀ u, Move n u → ∀ a, d (a+u) = d a) (a : Site) :
    core p d a = d a := by
  have e (l : List Pair) (i : l ⊆ tail p a) : (l.map (sample d)).sum = 0 := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have v := (PeriodPath.estimate p a z (i (List.mem_cons_self ..))).2.1
      simp only [List.map_cons,List.sum_cons,ih (fun _ y => i (List.mem_cons_of_mem z y)),add_zero,
        sample,FilteredPairs.second,r _ v,sub_self]
  simpa only [e _ (List.Subset.refl _),add_zero] using (PeriodPath.exact p d a).symm

theorem total (p : 0 < n) (u : S.Nonempty) (J : ℝ) (B : Finset Site)
    (h : ∀ a, ‖d a‖ ≤ 1) (v : ∀ a, average S d a = 0)
    (r : ∀ u, Move n u → ∀ a, d (a+u) = d a) :
    TailSplit.localPart P J p S B d = (∑' a, P.coupling J a * d a)/2 := by
  have a := swap S (PowerMask.effective_sum P S) h
  have b := collect P p u B d
  simp only [v,mul_zero,tsum_zero] at a
  simp only [constant p r] at b
  have c : HasSum (fun a => (if a ∈ B then P.rest S a * d a else 0))
      (∑ a ∈ B, P.rest S a * d a) := by
    simpa using (hasSum_sum_of_ne_finset_zero (s := B)
      (f := fun a => if a ∈ B then P.rest S a * d a else 0) (fun i hi => by simp [hi]))
  have e : HasSum (fun a => exchange J a * d a) (FilterSwap.localExchange J d) := by
    have z : FilterSwap.localExchange J d = ∑ a ∈ bonds, exchange J a * d a :=
      sum_congr rfl (fun i k => by rw [exchange,ite_eq_left k])
    rw [z]
    exact hasSum_sum_of_ne_finset_zero fun i k => by simp [exchange,k]
  have t (i : Site) : P.coupling J i * d i =
      average S (P.effective S) i * d i + (if i ∈ B then P.rest S i * d i else 0) +
      outside B (P.rest S) i * d i - exchange J i * d i := by
    rw [Exponent.coupling,P.decomposition S i]
    by_cases w : i ∈ B <;> simp [outside,w] <;> ring
  simp only [TailSplit.localPart,v,mul_zero,zero_add,t]
  rw [((a.add c).add b |>.sub e).tsum_eq,zero_add]

variable (z : tile n x = x) (l : clean (SpectralLaw.box n) (n+1) x)

include z l in
theorem repeat_pair (u : Site) (m : Move (n+1) u) (a : Site) :
    pair (law n x) (a+u) = pair (law n x) a := by
  rw [pair_eq,pair_eq,z]
  refine congrArg (· / area n) (sum_congr rfl fun i _ => ?_)
  have v := sub_eq_zero.mp ((l (a+i)).2 u m)
  rw [show a+u+i = a+i+u by abel,v]

include z l in
theorem mean_pair (b : Site) : (∑ i ∈ SpectralLaw.box n, pair (law n x) (b+i)) = 0 := by
  simp only [pair_eq,z,← sum_div]
  rw [sum_comm]
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro j _
  have e := (l (b+j)).1
  have a := (div_eq_zero_iff.mp e).resolve_right (area_pos n).ne'
  simp_rw [show ∀ i : Site, b+i+j = b+j+i from fun i => by abel,← mul_sum,a,mul_zero]

include z l in
theorem zero (a : Site) : average (SpectralLaw.box n) (pair (law n x)) a = 0 := by
  rw [average,sum_product,sum_comm]
  have t (i j : Site) : a+(i-j) = a-j+i := by abel
  simp_rw [t,mean_pair z l,sum_const_zero,zero_div]

include z l in
theorem identity (B : Finset Site) (J : ℝ) :
    TailSplit.localPart P J (Nat.succ_pos n) (SpectralLaw.box n) B (pair (law n x)) =
      P.bulk (pair (law n x)) J := by
  rw [total P _ (SpectralLaw.point n) _ _ (SpectralGap.bound_one (correlation (invariant n x)))
    (zero z l) (repeat_pair z l),PowerGibbs.series P (invariant n x)]

end Dipolar.PureKernel
