module

public import Dipolar.OrdinaryShapes

/-!
# The first two excitation levels at the ordinary width-one tie

The single-spin cost is shared. In the second level a reversed
diagonal has opposite spins and pays twice the single-spin cost
less the four copies of the diagonal coupling.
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
open Dipolar.OrdinaryTie
open Dipolar.OrdinaryShapes
open Dipolar.OpenHamiltonian (coupling)
open Dipolar.FlipEnergy (link)
namespace Dipolar.OrdinarySpectrum

def diagonal := 2*spinCost - √2
def level : Option Bool → ℝ
  | none => spinCost
  | some _ => diagonal

variable {h : ℕ} {D : Finset Site} {y : Config} {a : Site} {t : Option Bool}

theorem order : 0 < spinCost ∧ spinCost < diagonal ∧ diagonal + 1/100 < 12/5 ∧
    diagonal < 2*spinCost := by
  have s : (1414:ℝ)/1000 ≤ √2 := GaussianMoment.lower (by norm_num)
  have q : √2 ≤ 1415/1000 := GaussianMoment.upper (by norm_num) (by norm_num)
  unfold diagonal
  constructor
  · linarith only [StripConstants.lower]
  exact ⟨by linarith only [StripConstants.lower,q],by linarith only [AxialSupport.upper,s],
    by linarith only [s]⟩

theorem same (J : ℝ) (x : Config) (i : Site) : link x J i i = 0 := by
  simp [link,OpenHamiltonian.origin]

theorem one (v : widths h) (g : Agrees D (phase h) y)
    (r : reversal (phase h) y {a}) : difference (s 1) D (phase h) y = spinCost := by
  simp [FlipEnergy.uniform (field v) g r,same]

theorem diagonal_bond (J : ℝ) (b : Bool) :
    coupling J (offset b) = √2/4 ∧ coupling J (-offset b) = √2/4 := by
  cases b <;> norm_num [offset,OpenHamiltonian.formula,radiusSq,
    GaussianMoment.value (by norm_num : (0:ℝ)<2)]

theorem opposite (v : widths h) (b : Bool) (r : across h a) :
    spin a (phase h) * spin (a+offset b) (phase h) = -1 := by
  obtain ⟨i,j⟩ := a
  change (window h).phase i ≠ 1 at r
  have e := (stencil v i (j+(offset b).2)).2.2
  have u := (stencil v i j).1
  change spin (i,j) _ * spin (i+1,j+(offset b).2) _ = _
  simp [e,u,r,value,spin_sq]

theorem pair (v : widths h) (g : Agrees D (phase h) y)
    (b : Bool) (r : across h a) (f : reversal (phase h) y (sites a (some b))) :
    difference (s 1) D (phase h) y = diagonal := by
  have t : a ∉ ({a+offset b}:Finset Site) := by simp [offset,Prod.ext_iff]
  rw [FlipEnergy.uniform (field v) g f,sites,card_insert_of_notMem t,card_singleton]
  simp only [sum_insert t,sum_singleton,same,add_zero,zero_add]
  rw [link,link,add_sub_cancel_left,show a - (a + offset b) = -offset b by abel,
    (diagonal_bond _ _).1,(diagonal_bond _ _).2,mul_comm (spin (a+offset b) _),
    opposite v b r,diagonal]
  push_cast
  ring

theorem exact_cost (v : widths h) (g : Agrees D (phase h) y)
    (u : allowed h a t) (e : y = change (phase h) a t) :
    difference (s 1) D (phase h) y = level t := by
  have k : reversal (phase h) y (sites a t) := by rw [e]; exact fun _ => different
  cases t with
  | none => exact one v g k
  | some b => exact pair v g b (u.resolve_left (by simp)) k

theorem spectrum (v : widths h) (g : Agrees D (phase h) y) (z : y ≠ phase h) :
    difference (s 1) D (phase h) y ≤ 12/5 ↔
      ∃ a t, allowed h a t ∧ y = change (phase h) a t ∧
        difference (s 1) D (phase h) y = level t := by
  constructor
  · intro e
    obtain ⟨p,k,b,m⟩ := classified v g z e
    exact ⟨p,k,b,m,exact_cost v g b m⟩
  rintro ⟨_,k,_,_,r⟩
  rw [r]
  cases k <;> simp only [level] <;> linarith only [order.2.1,order.2.2.1]

end Dipolar.OrdinarySpectrum
