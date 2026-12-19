module

public import Dipolar.StripPrices

/-!
# The two ordinary backgrounds

In both backgrounds the symmetrized single-site field is constant.
In width two the right neighbor agrees exactly in the even columns.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal)
open Dipolar.TiedBackground (widths mid)
open Dipolar.StripeStrip Dipolar.StripShape
open Dipolar.StencilReading (value)
open Dipolar.FirstBand (s)
open Dipolar.LimitEnergy (spinCost)
open Dipolar.GibbsEnergy (config)
open Thermal.StripeSignal (stripe)
open scoped Classical
open Dipolar.PatternTable
open Dipolar.PeriodizeChange
namespace Dipolar.OrdinaryTie

def phase (h : ℕ) := config (stripe h false)

variable {h : ℕ}

theorem read (p : 0 < h) (i j : ℤ) : spin (i,j) (phase h) = run h i := by
  have e := GibbsStripes.axial p false false i j
  simp only [AxialSum.along,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,
    Prod.mk_add_mk,zero_add,add_zero,one_mul] at e
  exact e

theorem member (v : widths h) : StripeLaw.optimal (s 1) 1 (phase h) := by
  have p : 0 < h := by unfold widths at v; omega
  rw [ordinary (BandCost.chosen (by decide : 1 ≤ 1))]
  exact ⟨h,(GibbsStability.widths (by decide : 0 < 1) false).mpr v,
    (GibbsStripes.shape p false _).mpr (Thermal.Patterns.reference _ _)⟩

theorem symm (v : widths h) : TiedBackground.centered (phase h) := by
  have p : 0 < h := by unfold widths at v; omega
  rintro ⟨i,j⟩ ⟨k,l⟩
  change mid (phase h) (i,j) (k,l) = mid (phase h) (0,0) (k,l)
  simp only [mid,Prod.mk_add_mk,show -((k,l):Site) = (-k,-l) by rfl,add_zero,read p]
  rcases v with rfl|rfl
  · norm_num [run]; split_ifs <;> norm_num <;> omega
  exact TiedBackground.two i k

theorem field (v : widths h) : UniformField.constant (s 1) spinCost (phase h) := by
  have w := BandCost.chosen (by decide : 1 ≤ 1)
  have e : Exact (s 1) (StripeEnergy.reference (s 1) 1) (StripeLaw.optimal (s 1) 1) :=
    fun _ _ inv a => StripeMinimum.sufficient inv w a 0
  rw [← LimitEnergy.reference,Plateau.matching,← FirstBand.one (s 1)]
  exact UniformField.periodic StripeCell.preserved e (member v)
    (StripePeierls.periodic (member v)) (symm v)

def window (h : ℕ) : Window where
  lo := 0
  hi := 0
  phase i := if h = 1 then 0 else if i%2 = 0 then 1 else 2
  bound _ := by split_ifs <;> decide
  step i := by
    by_cases a : h = 1
    · simp [a,StripeStencil.next]
    simp only [ite_eq_right a]
    split_ifs <;> first | decide | omega

theorem stencil (v : widths h) : pattern (window h) (phase h) := by
  have p : 0 < h := by unfold widths at v; omega
  intro i j
  simp only [read p]
  rcases v with rfl|rfl <;> norm_num [run,window,value] <;> split_ifs <;> norm_num <;> omega

end Dipolar.OrdinaryTie
