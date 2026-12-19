module

public import Dipolar.OffsetPairs

/-!
# Exact energy after collecting the period channels

The displacement sum can be exchanged with the two finite sums over
marks. This includes diagonal terms and leaves no boundary correction.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.PeriodMark Dipolar.PeriodPath
open Dipolar.DefectChannels Dipolar.FiniteFilter Dipolar.DefectCore
open Dipolar.FilteredPairs (mean step)
open Dipolar.OffsetPairs

namespace Dipolar.MarkEnergy

variable (P : Exponent)

variable {n : ℕ} {D : Finset Site} {y : Config}

theorem pick (D : Finset Site) (b i : Site) (f : Site → ℝ)
    (h : b+i ∉ D → f (b+i) = 0) :
    ∑ j ∈ D, (if b = j-i then f j else 0) = f (b+i) := by
  simp only [eq_sub_iff_add_eq,sum_ite_eq]
  split
  · rfl
  · exact (h ‹_›).symm

variable (s : supported (SpectralLaw.box n) (n+1) D y)

include s in
theorem at_pair (r : Pair) (a : Site) (b : r ∈ tail (Nat.succ_pos n) a) (i : Site) :
    ∑ j ∈ D, (if r.offset = j-i then
       (read n y i).diff (-r.first) * (read n y j).diff r.next else 0) =
      step (-r.first) y i * step r.next y (r.offset+i) := by
  have v := PeriodPath.estimate _ _ _ b
  simp only [jump _ _ _ (opposite v.1),jump _ _ _ v.2.1]
  exact pick D r.offset i (fun j => step (-r.first) y i * step r.next y j)
    (fun h => by rw [(s _ h).2 _ v.2.1,mul_zero])

include s in
theorem at_list (a : Site) (l : List Pair) (e : l ⊆ tail (Nat.succ_pos n) a) :
    ∑ i ∈ D, ∑ j ∈ D, pulse l (j-i) (read n y i) (read n y j) = (l.map (jumps D y)).sum := by
  induction l with
  | nil => simp [pulse]
  | cons r l ih =>
    simp only [pulse,List.map_cons,List.sum_cons,sum_add_distrib]
    simp_rw [at_pair s r a (e (List.mem_cons_self ..))]
    exact congrArg (fun z => jumps D y r + z) (ih (fun _ g => e (List.mem_cons_of_mem r g)))

include s in
theorem rest_energy (B : Finset Site) :
    ∑ i ∈ D, ∑ j ∈ D, kernel P (Nat.succ_pos n) (SpectralLaw.box n) B
      (j-i) (read n y i) (read n y j) =
    ∑' a, outside B (P.rest (SpectralLaw.box n)) a * residual (Nat.succ_pos n) D y a := by
  let f := fun i j => term P (Nat.succ_pos n) (SpectralLaw.box n) B (j-i) (read n y i) (read n y j)
  have g (i j : Site) (_ : j ∈ D) : Summable (f i j) := series P _ (SpectralLaw.point n) _ _ _ _
  have k (i : Site) (_ : i ∈ D) := summable_sum (g i)
  change ∑ i ∈ D, ∑ j ∈ D, ∑' a, f i j a = _
  simp_rw [← Summable.tsum_finsetSum (g _)]
  rw [← Summable.tsum_finsetSum k]
  refine tsum_congr (fun a => ?_)
  simp only [f,term,← mul_sum]
  rw [at_list s a _ (List.Subset.refl _)]
  rfl

def bulk (S B : Finset Site) (b : Site) := outside B (P.effective S) b * 4

def oriented (n : ℕ) (B : Finset Site) (b : Site) (x y : Mark) :=
  bulk P (SpectralLaw.box n) B b * x.scalar * y.scalar +
    kernel P (Nat.succ_pos n) (SpectralLaw.box n) B b x y

theorem bulk_single (n : ℕ) (B : Finset Site) (y : Config) (i j : Site) :
    bulk P (SpectralLaw.box n) B (j-i) * (read n y i).scalar * (read n y j).scalar =
      outside B (P.effective (SpectralLaw.box n)) (j-i) *
      (mean (SpectralLaw.box n) y i * mean (SpectralLaw.box n) y j) := by
  rw [bulk,value,value]
  ring

include s in
theorem bulk_row (B : Finset Site) (i : Site) :
    HasSum (fun a => outside B (P.effective (SpectralLaw.box n)) a *
        (mean (SpectralLaw.box n) y i * mean (SpectralLaw.box n) y (a+i)))
      (∑ j ∈ D, bulk P (SpectralLaw.box n) B (j-i) * (read n y i).scalar * (read n y j).scalar) := by
  apply (Equiv.subRight i).hasSum_iff.mp
  simp only [Function.comp_def,Equiv.subRight_apply,sub_add_cancel,bulk_single]
  apply hasSum_sum_of_ne_finset_zero
  intro j e
  rw [(s j e).1,mul_zero,mul_zero]

include s in
theorem identity (B : Finset Site) :
    (∑ i ∈ D, ∑ j ∈ D, oriented P n B (j-i) (read n y i) (read n y j)) / 2 =
      TailSplit.longPart P (Nat.succ_pos n) (SpectralLaw.box n) B D y := by
  have g := hasSum_sum (s := D) fun i _ => bulk_row P s B i
  simp only [← mul_sum] at g
  have w : HasSum (fun a => outside B (P.effective (SpectralLaw.box n)) a *
      mass (SpectralLaw.box n) D y a) _ := g
  have k := TailSplit.converges P (Nat.succ_pos n) (SpectralLaw.point n) B D y
  have t : Summable (fun a => outside B (P.rest (SpectralLaw.box n)) a *
      residual (Nat.succ_pos n) D y a) := by
    simpa only [TailSplit.coupling,add_sub_cancel_left] using k.sub w.summable
  simp only [oriented,sum_add_distrib,rest_energy P s,TailSplit.longPart]
  rw [← (w.add t.hasSum).tsum_eq]
  rfl

end Dipolar.MarkEnergy
