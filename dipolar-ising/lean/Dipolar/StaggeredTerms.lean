module

public import Dipolar.WallActivity

/-!
# The two-term checkerboard law and the exceptional term at index two
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.TiedBackground Dipolar.PatternTable
open Dipolar.WallSpectrum (energy rate)
open Dipolar.GibbsStability (exchange)
open Dipolar.WallIsolation (anchor)
open Dipolar.SixSpin (price)
open scoped Classical
open Dipolar.WallShapes (level)
open Dipolar.SpinCutoff (Choice)
open Dipolar.LabelSlope (Labels rep)
open Dipolar.CheckerSelection (cost)
open Filter Topology
open Dipolar.Coexistence (Curve Pattern)
open Thermal.Crossing (separation separation_bounds)
open Dipolar.WallActivity (first)
namespace Dipolar.StaggeredTerms

def wide (h : ℕ) (β : ℝ) :=
  first (h+1) β + if h = 2 then WallActivity.next 3 (exchange true 2) β else 0

def series (h : ℕ) (β : ℝ) :=
  -(h:ℝ)/2 * exp (-(β*energy (h+1))) + ((h:ℝ)+1)/2 * exp (-(β*energy h)) -
    if h = 2 then exp (-(β*price 3 (exchange true 2))) else 0

def Expansion (h : ℕ) (J : ℝ → ℝ) :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    |β*(J β⁻¹ - exchange true h) - series h β| ≤ C * exp (-(β*(energy h + r)))

variable {h : ℕ} {a b : ℝ} {J : ℝ → ℝ} {f : Pattern h true → Thermal.TwinSlopes.Laws}

theorem exceptional (β : ℝ) : series 2 β =
    -exp (-(β*energy 3)) - exp (-(β*price 3 (exchange true 2))) + 3/2 * exp (-(β*energy 2)) := by
  norm_num [series]
  ring

theorem regular (p : 3 ≤ h) (β : ℝ) : series h β =
    -(h:ℝ)/2 * exp (-(β*energy (h+1))) + ((h:ℝ)+1)/2 * exp (-(β*energy h)) := by
  rw [series,ite_eq_right (by omega),sub_zero]

theorem multiplicities (p : 0 < h) (β : ℝ) :
    first h β - wide h β = separation h * series h β := by
  by_cases t : h = 2
  · subst h
    norm_num [first,wide,WallActivity.next,separation,series]
    ring
  rw [wide,ite_eq_right t,add_zero,series,ite_eq_right t,sub_zero]
  unfold first separation
  push_cast
  field_simp
  ring

theorem activities (p : 2 ≤ h) (t : 0 < h) :
    ∃ Y, energy h < Y ∧
      (∀ c : Choice h true, EnergyList.Data c (rep t true false) (energy (h+1)) Y (first h)) ∧
      (∀ c : Choice h true, EnergyList.Data c (rep t true true) (energy (h+1)) Y (wide h)) := by
  have d := WallSpectrum.decrease t
  have z : 0 ≤ energy (h+1) := by linarith only [SixBounds.lower (Nat.succ_pos h)]
  by_cases s : h = 2
  · subst h
    let Y := min (cost + 46/1000) (energy 3 + 2*rate 3 (exchange true 2))
    have r : energy 2 < Y := lt_min (by rw [SixBounds.second]; norm_num) SixBounds.exceptional
    have u : Y ≤ cost + 46/1000 := min_le_left ..
    have k : energy 3 ≤ Y := d.le.trans r.le
    refine ⟨Y,r,WallActivity.one p (.inl rfl) rfl z d.le k (by rw [SixBounds.second];exact u),?_⟩
    have e : wide 2 = fun β => first 3 β + WallActivity.next 3 (exchange true 2) β := by
      ext β
      simp [wide]
    rw [e]
    exact WallActivity.both p (.inr rfl) rfl z le_rfl k u (min_le_right ..)
  have l : energy h < energy (h+1) + 46/1000 := by
    linarith only [SixBounds.close (by omega : 3 ≤ h)]
  have o := d.le.trans l.le
  refine ⟨_,l,WallActivity.one p (.inl rfl) rfl z d.le o (by linarith only [d]),?_⟩
  have e : wide h = first (h+1) := by ext β; simp [wide,s]
  rw [e]
  exact WallActivity.one p (.inr rfl) rfl z le_rfl o le_rfl

theorem expansion (p : 2 ≤ h) (c : Curve h true a b J f) : Expansion h J := by
  have t : 0 < h := by omega
  have l := SixBounds.lower (Nat.succ_pos h)
  have n : 0 < energy (h+1) := by linarith only [l]
  have v : energy h < 2*energy (h+1) := by
    linarith only [l,WallSpectrum.cutoff p]
  obtain ⟨Y,r,left,right⟩ := activities p t
  obtain ⟨s,C,i,j,k⟩ := SecondActivity.coefficient c (LabelSlope.right t true false)
    (LabelSlope.right t true true) t n (WallSpectrum.decrease t).le r v left right
  have q := (separation_bounds t).1
  refine ⟨s,C/separation h,i,div_pos j q,?_⟩
  filter_upwards [k] with β e
  rw [multiplicities t,show β*separation h*(J β⁻¹-exchange true h) - separation h*series h β =
    separation h * (β*(J β⁻¹-exchange true h) - series h β) by ring,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_mul,abs_of_pos q] at e
  rw [show exp (-(β * (energy h + s))) = exp (-(β*s))/exp (β*energy h) by
    rw [← Real.exp_sub];congr 1;ring]
  field_simp
  rw [one_div]
  linarith only [e]

theorem all (p : 2 ≤ h) :
    (∃ a b J f, Curve h true a b J f ∧ Expansion h J) ∧ FixedExchange.selected h true (h+1) := by
  obtain ⟨_,⟨a,b,J,f,c,_⟩,v⟩ := StaggeredSelection.theorem_four p
  exact ⟨⟨a,b,J,f,c,expansion p c⟩,v⟩

end Dipolar.StaggeredTerms
