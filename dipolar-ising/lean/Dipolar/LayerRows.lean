module

public import Dipolar.LayerKernel

/-!
# Expanding a finite reversal by horizontal layers
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary
open Dipolar.FiniteChange
open Dipolar.FirstBand (s)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open Dipolar.MixedStripe (columns heights)
open Dipolar.RunSite (price)
open Dipolar.RunEnergy (expense)
open Dipolar.RunLength (E)
open Dipolar.PatternTable (run)
open scoped Classical
open Real
open Dipolar.LayerCount (overlap loss runs)
open Dipolar.LayerMoment (debit)
open Dipolar.LayerKernel (line pair defect)
namespace Dipolar.LayerRows

def F (A : Finset Site) (i : ℤ) := (heights A).filter fun t => (i,t) ∈ A
def G (A : Finset Site) (t : ℤ) := (columns A).filter fun i => (i,t) ∈ A
def parallel (w : ℕ) (J : ℝ) (i j : ℤ) :=
  run w i * run w j * line J (j-i)
def plane (w : ℕ) (J : ℝ) (C : Finset ℤ) :=
  ∑ i ∈ C, (price w i J + 2 * ∑ j ∈ C, parallel w J i j)
def flat (w : ℕ) (J : ℝ) (A : Finset Site) :=
  ∑ t ∈ heights A, plane w J (G A t)

variable {w h : ℕ} {i j t : ℤ} {A : Finset Site}

theorem memF : t ∈ F A i ↔ (i,t) ∈ A := by
  rw [F,mem_filter]
  exact ⟨fun z => z.2,fun e => ⟨mem_image.mpr ⟨_,e,rfl⟩,e⟩⟩

theorem memG : i ∈ G A t ↔ (i,t) ∈ A := by
  rw [G,mem_filter]
  exact ⟨fun z => z.2,fun e => ⟨mem_image.mpr ⟨_,e,rfl⟩,e⟩⟩

theorem occupied : (F A i).Nonempty ↔ i ∈ columns A := by
  constructor
  · rintro ⟨t,e⟩
    exact mem_image.mpr ⟨_,memF.mp e,rfl⟩
  intro a
  obtain ⟨⟨u,t⟩,b,rfl⟩ := mem_image.mp a
  exact ⟨t,memF.mpr b⟩

theorem regroup (A : Finset Site) (f : Site → ℝ) :
    ∑ a ∈ A, f a = ∑ i ∈ columns A, ∑ t ∈ F A i, f (i,t) := by
  have s : ((columns A ×ˢ heights A).filter (fun a => a ∈ A)) = A := by
    ext u
    rw [mem_filter,mem_product]
    exact ⟨fun b => b.2,fun e =>
      ⟨⟨mem_image_of_mem _ e,mem_image_of_mem _ e⟩,e⟩⟩
  conv => lhs;rw [← s,sum_filter,sum_product]
  simp_rw [F,sum_filter]

theorem pair_sum (A : Finset Site) (p : 0 < w) (J : ℝ) (i j : ℤ) :
    (∑ t ∈ F A i, ∑ u ∈ F A j, link (phase w) J (i,t) (j,u)) =
      run w i * run w j * pair J (j-i) (F A i) (F A j) := by
  simp only [link,Prod.mk_sub_mk,read p,LayerKernel.pair,sum_mul,mul_comm (run w i * run w j)]

theorem expand (p : 0 < w) (J : ℝ) (A : Finset Site) :
    expense w J A = ∑ i ∈ columns A, ((F A i).card * price w i J +
      2 * ∑ j ∈ columns A, run w i * run w j * pair J (j-i) (F A i) (F A j)) := by
  rw [expense,regroup]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  simp_rw [regroup A (link (phase w) J _)]
  rw [sum_comm]
  simp_rw [pair_sum A p]

theorem collect (A : Finset Site) (f : ℤ → ℤ → ℝ) :
    (∑ t ∈ heights A, ∑ i ∈ G A t, ∑ j ∈ G A t, f i j) =
      ∑ i ∈ columns A, ∑ j ∈ columns A, overlap (F A i) (F A j) 0 * f i j := by
  simp_rw [G,sum_filter,LayerCount.formula,F,sum_filter,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=columns A)]
  refine sum_congr rfl fun t e => ?_
  split
  · simp [e]
  simp

theorem level (w : ℕ) (J : ℝ) (A : Finset Site) :
    flat w J A = ∑ i ∈ columns A, ((F A i).card * price w i J +
      2 * ∑ j ∈ columns A, overlap (F A i) (F A j) 0 * parallel w J i j) := by
  simp only [flat,plane,sum_add_distrib,← mul_sum,collect]
  congr 1
  simp_rw [G,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

theorem stable (a : 2 ≤ h) (k : w = h ∨ w = h+1) (A : Finset Site) :
    0 ≤ expense w (s h) A := by
  obtain ⟨c,q,f⟩ := LocalLoss.charge a
  have v := SecondBudget.realization w A
  have g : Agrees A (phase w) (SecondBudget.flip w A) :=
    fun i e => not_ne_iff.mp (mt (v i).mp e)
  have r : 1 ≤ h := by omega
  have l := MixedBudget.optimal r k
  have z := LocalPenalty.transfer StripeCell.preserved
    (fun _ _ inv t => StripeMinimum.sufficient inv (BandCost.chosen r) t 0)
    l (StripePeierls.periodic l) g (LocalTriangle.cont_cost h)
    (LocalTriangle.cost_nn _) (fun μ b inv => LE.le.trans
      (le_add_of_nonneg_right (mul_nonneg q.le (MeasureTheory.integral_nonneg
        (fun x => show 0 ≤ LocalLoss.signal h x from sq_nonneg _)))) (f μ b inv)) ∅
  rw [RunEnergy.energy (by omega) g v,sum_empty] at z
  exact z

end Dipolar.LayerRows
