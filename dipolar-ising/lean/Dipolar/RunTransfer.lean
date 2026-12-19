module

public import Dipolar.RunActivities

/-!
# From a finite-change cutoff to the coexistence curve

A lower bound for changes meeting two columns is the remaining
static hypothesis. Once supplied, the pressure estimate retains
all runs through any smaller energy below twice the minimum.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip (reversal boxAt)
open Dipolar.RunSeries (line)
open Dipolar.RunSite (price)
open Dipolar.StaggeredSelection (zetaThree cube)
open Dipolar.OrdinaryTie (phase read)
open Dipolar.WallProfile (wall)
open Dipolar.FlipEnergy (link)
open Dipolar.OpenHamiltonian (coupling)
open scoped Classical
open Dipolar.RunEnergy (expense U)
open Dipolar.RunEnergy (tail)
open Filter Topology
open Dipolar.RunLength (first E lengths)
open Dipolar.FirstBand (s)
open Dipolar.RunSeparation (Safe)
open Dipolar.BlockCount (density places)
open Dipolar.StripeFrame (chart)
open Dipolar.SingleColumn (vertical)
open Dipolar.RunAnchors (allowed change)
open Dipolar.SpinCutoff (Choice)
open Dipolar.LabelSlope (Labels)
open Dipolar.RunCatalog (moves Cut)
open Dipolar.LabelSlope (rep)
open Real (exp)
open Dipolar.RunActivities (Lists)
open Dipolar.Coexistence (Curve Pattern)
open Thermal.Crossing (separation)
namespace Dipolar.RunTransfer

def price (h : ℕ) := E (h+1) (s h)
def mult (h : ℕ) : ℝ := (lengths (h+1)).card

structure Bounds (h : ℕ) (X Y : ℝ) : Prop where
  narrow : Safe h (s h) X
  wide : Safe (h+1) (s h) Y
  first : Cut h (s h) X
  second : Cut (h+1) (s h) Y

def location (h : ℕ) (J : ℝ → ℝ) :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    |exp (β*price h) * (β*(J β⁻¹ - s h)) + h*mult h| ≤ C * exp (-(β*r))

variable {h : ℕ} {a b X Y B : ℝ} {J : ℝ → ℝ} {f : Pattern h false → Thermal.TwinSlopes.Laws}
  {S T : Finset ℕ}

theorem compare (p : 0 < h) (v : Curve h false a b J f) (t : Bounds h X Y)
    (d : price h ≤ B) (x : B < X) (y : B < Y) (z : B < 2*price h)
    (l : Lists h (s h) B S) (r : Lists (h+1) (s h) B T) :
    ∃ u C : ℝ, 0 < u ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      |exp (β*B) * (β*separation h*(J β⁻¹ - s h) -
        (RunActivities.total S h (s h) β - RunActivities.total T (h+1) (s h) β))| ≤
        C * exp (-(β*u)) := by
  obtain ⟨k,i,o⟩ := RunCatalog.gap p (s h) B
  obtain ⟨m,j,q⟩ := RunCatalog.gap (Nat.succ_pos h) (s h) B
  let Z := min (min X Y) (min k m)
  have e : B < Z := lt_min (lt_min x y) (lt_min i j)
  obtain ⟨⟨a₀,a₁⟩,a₂,a₃⟩ := show (Z ≤ X ∧ Z ≤ Y) ∧ Z ≤ k ∧ Z ≤ m by
    simp [Z,min_le_iff]
  have w := d.trans e.le
  exact SecondActivity.coefficient v (LabelSlope.right p false false)
    (LabelSlope.right p false true) p t.wide.positive d e z
    (RunActivities.data t.narrow t.first (q := rep p false false) rfl t.wide.positive.le
      (RunLength.wider p _).le w a₀ (fun n g z => o n g (z.trans_le a₂)) l)
    (RunActivities.data t.wide t.second (q := rep p false true) rfl t.wide.positive.le
      le_rfl w a₁ (fun n g z => q n g (z.trans_le a₃)) r)

theorem count (p : 0 < h) (β : ℝ) :
    exp (β*price h) * RunActivities.total (lengths (h+1)) (h+1) (s h) β =
      separation h * (h*mult h) := by
  rw [RunActivities.count (Nat.succ_pos _)]
  have e : exp (β*price h) * exp (-(β*E (h+1) (s h))) = 1 := by
    rw [price,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold separation mult
  push_cast
  have t : (h:ℝ) ≠ 0 := by positivity
  rw [show 2 / ((h:ℝ)*(h+1)) * (h*((lengths (h+1)).card:ℝ)) =
    ((lengths (h+1)).card:ℝ)*(2/(h+1)) by field_simp]
  linear_combination ((lengths (h+1)).card:ℝ)*(2/(h+1))*e

theorem expand (p : 0 < h) (v : Curve h false a b J f) (t : Bounds h X Y)
    (x : price h < X) (y : price h < Y) : location h J := by
  have w : 0 < price h := t.wide.positive
  obtain ⟨r,C,r₀,C₀,e⟩ := compare p v t le_rfl x y (by linarith only [w])
    (RunActivities.empty p (RunLength.wider p _)) (RunActivities.least (Nat.succ_pos h) _)
  have k := (Thermal.Crossing.separation_bounds p).1
  refine ⟨r,C/separation h,r₀,div_pos C₀ k,?_⟩
  filter_upwards [e] with β u
  have q : RunActivities.total ∅ h (s h) β = 0 := by simp [RunActivities.total]
  rw [q,zero_sub,sub_neg_eq_add,mul_add,count p] at u
  rw [div_mul_eq_mul_div,le_div_iff₀ k,← abs_of_pos k,← abs_mul]
  convert u using 2
  ring

theorem below (p : 0 < h) (v : location h J) : ∀ᶠ β : ℝ in atTop, J β⁻¹ < s h := by
  obtain ⟨r,C,u,_,v⟩ := v
  have m : 0 < mult h := by
    rw [mult,RunLength.multiplicity]
    split <;> norm_num
  have l := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (StripCooling.linear u))).const_mul C
  rw [mul_zero] at l
  filter_upwards [v,eventually_gt_atTop (0:ℝ),
    l.eventually (gt_mem_nhds (show (0:ℝ) < h*mult h by positivity))] with β e k j
  change C * exp (-(β*r)) < h*mult h at j
  by_contra! b
  have z := mul_nonneg (Real.exp_pos (β*price h)).le (mul_nonneg k.le (sub_nonneg.mpr b))
  linarith only [z,j,(abs_le.mp e).2]

theorem consequence (p : 0 < h) (t : Bounds h X Y) (x : price h < X) (y : price h < Y) :
    (∃ a b J f, Curve h false a b J f ∧ location h J) ∧
    FixedExchange.selected h false (h+1) := by
  obtain ⟨a,b,J,f,v⟩ := Coexistence.transition p false
  have u := expand p v t x y
  exact ⟨⟨a,b,J,f,v,u⟩,FixedExchange.wide p v (below p u)⟩

end Dipolar.RunTransfer
