module

public import Dipolar.AxisCutoff

/-!
# The first excitation at the staggered crossing

Every lowest-energy change is a two-by-two block reversal. The
checkerboard admits all anchors. The width-two background admits
exactly the odd columns. A common positive gap separates these
changes from every other nonempty finite change.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.PlaneEnergy Dipolar.Stationary
open Dipolar.StrongPlaquette Dipolar.RectangleFlip Dipolar.FiniteChange
open Dipolar.TiedBackground Dipolar.PatternTable
open Dipolar.BlockDefect (patch)
open Dipolar.CheckerSelection (cost)
open Dipolar.SpectralGap (sign)
namespace Dipolar.FirstExcitation

def gap := min RectangleGap.gap (273/200 - cost)

theorem positive : 0 < gap := lt_min RectangleGap.pos (sub_pos.mpr AxisCutoff.cutoff)

theorem box (a : Site) : boxAt a 2 2 = patch a := by
  ext i
  rw [BlockDefect.mem]
  simp only [boxAt,mem_product,mem_Ico]
  omega

theorem one (a : Site) : alternating (phase 1) (patch a) := by
  have e (i : Site) : neel i * spin i (phase 1) = 1 := by
    rw [RectangleSplit.phase_one,neel,mul_mul_mul_comm,sign_square,sign_square,one_mul]
  exact fun i _ j _ => (e i).trans (e j).symm

theorem column (i : Site) : neel i * spin i (phase 2) = sign i.1 * run 2 i.1 := by
  obtain ⟨k,j⟩ := i
  rw [neel,TiedBackground.read (by decide : 0 < 2)]
  simp only
  linear_combination sign k * run 2 k * sign_square j

theorem adjacent (i : ℤ) :
    sign i * run 2 i = sign (i+1) * run 2 (i+1) ↔ i%2 = 1 := by
  have z : sign i ≠ 0 := by
    intro e
    have h := SpectralGap.sign_norm i
    rw [e,norm_zero] at h
    norm_num at h
  rw [sign_add,SpectralGap.sign_one,mul_assoc,mul_right_inj' z]
  norm_num [run]
  split_ifs <;> norm_num <;> omega

theorem two (a : Site) : alternating (phase 2) (patch a) ↔ BlockCount.oddColumn a := by
  constructor
  · intro h
    have b : (a.1+1,a.2) ∈ patch a := BlockDefect.mem.mpr (by simp)
    have t := h _ (BlockDefect.anchor a) _ b
    rw [column,column] at t
    exact (adjacent _).mp t
  · intro h
    have t (i : Site) (e : i ∈ patch a) :
        neel i * spin i (phase 2) = sign a.1 * run 2 a.1 := by
      rw [column]
      rw [BlockDefect.mem] at e
      rcases show i.1 = a.1 ∨ i.1 = a.1+1 by omega with v|v
      · rw [v]
      · rw [v,← (adjacent a.1).mpr h]
    exact fun i u j v => (t i u).trans (t j v).symm

theorem identify {x y : Config} {a : Site} (f : reversal x y (patch a)) :
    y = BlockDefect.flip x a := by
  ext i
  by_cases e : i ∈ patch a
  · have h := (f i).mpr e
    rw [BlockDefect.flip,ite_eq_left e]
    cases j : y i <;> cases k : x i <;> first | rfl | exact (h (j.trans k.symm)).elim
  · rw [BlockDefect.flip,ite_eq_right e]
    exact not_ne_iff.mp (mt (f i).mp e)

theorem isolated {h : ℕ} {P : Site → Prop} (w : widths h)
    (d : ∀ a, alternating (phase h) (patch a) ↔ P a) :
    BlockCount.isolated c₁ (phase h) P cost gap := by
  have k := TiedBackground.member w
  have t := TiedBackground.symm w
  constructor
  · intro a p
    have f : reversal (phase h) (BlockDefect.flip (phase h) a) (patch a) :=
      fun _ => BlockDefect.different
    have s : Agrees (patch a) (phase h) (BlockDefect.flip (phase h) a) :=
      fun i e => not_ne_iff.mp (mt (f i).mp e)
    have b := (d a).mpr p
    rw [← box] at f b
    exact (ReversalEnergy.evaluate k t s f b).trans RectangleGap.square
  intro D y same nz other
  rcases lt_or_ge (difference c₁ D (phase h) y) (273/200) with v|v
  · obtain ⟨a,m,n,r,b,f,e⟩ := RectangleFlip.rectangle k same nz v
    have z : ¬(m = 2 ∧ n = 2) := by
      rintro ⟨rfl,rfl⟩
      rw [box] at f e
      exact other ⟨a,(d a).mp e,identify f⟩
    rw [ReversalEnergy.evaluate k t same f e]
    exact (add_le_add_right (min_le_left _ _) _).trans (RectangleGap.isolated r b z)
  · exact le_trans (by unfold gap; linarith only [min_le_right RectangleGap.gap (273/200-cost)]) v

theorem spectrum : CheckerSelection.spectrum :=
  ⟨gap,positive,isolated (h:=1) (.inl rfl) (fun a => iff_true_intro (one a)),
    isolated (h:=2) (.inr rfl) two⟩

theorem selection :
    ∃ a B J f, Coexistence.Curve 1 true a B J f ∧ CheckerSelection.location J ∧
      CheckerSelection.bondSelection a ∧ CheckerSelection.convergence :=
  CheckerSelection.selection spectrum

end Dipolar.FirstExcitation
