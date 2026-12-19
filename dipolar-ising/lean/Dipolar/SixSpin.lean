module

public import Dipolar.StaggeredMargin

/-!
# The wall rectangle of size two by three
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.PlaneKernel Dipolar.PlaneEnergy Dipolar.Stationary
open Dipolar.StrongPlaquette Dipolar.RectangleFlip Dipolar.FiniteChange
open Dipolar.TiedBackground Dipolar.PatternTable Dipolar.WallProfile
open Dipolar.ReversalEnergy
open Dipolar.IntervalPairs (pairs overlap)
open Dipolar.RectangleSplit (side)
open Dipolar.CornerIntegral (corner)
open Dipolar.SpectralGap (sign)
open Dipolar.Periodization (kernel)
open Dipolar.WallSeries (line)
open Dipolar.CheckerSelection (cost single)
open Dipolar.GibbsStability (exchange)
open Dipolar.WallSpectrum (energy rate)
open Dipolar.StaggeredSelection (zetaThree)
open scoped Classical
namespace Dipolar.SixSpin

def price (w : ℕ) (J : ℝ) :=
  6*(3*zetaThree - 4*J + line w) - 28*(1-J) + 4*√2 + 1 - 8*(√5/25)

theorem ground (w : ℕ) :
    energy w = 12*zetaThree - 16 + 2*√2 + 4*line w := by
  rw [StaggeredSelection.formula,StaggeredSelection.barrier,
    StaggeredSelection.base,WallSeries.line]
  unfold WallSeries.value
  ring

theorem excess (w : ℕ) (J : ℝ) :
    price w J - energy w = 6*zetaThree - 11 + 2*√2 - 8*(√5/25) + 4*J + 2*line w := by
  rw [price,ground]
  ring

private def rows : Finset ℤ := {-2,-1,0,1,2}
private lemma expand (f : ℤ → ℝ) :
    ∑ i ∈ rows, f i = f (-2) + (f (-1) + (f 0 + (f 1 + f 2))) := by simp [rows]

private lemma outside {k : ℤ} (h : k ∉ rows) : pairs 3 k = 0 := by
  have e : overlap 3 k = 0 := by
    simp [rows] at h
    unfold overlap
    omega
  rw [pairs,e,Nat.cast_zero,zero_mul]

set_option maxHeartbeats 1500000 in
theorem pairs_cost :
    internal 2 3 = -14 * (1-c₁) + 2*√2 + 1/2 - 4*(√5/25) := by
  unfold internal
  rw [tsum_eq_sum (s := RectangleGap.span ×ˢ rows) (by
    intro a h
    rw [mem_product] at h
    by_cases b : a.1 ∈ RectangleGap.span
    · rw [outside (show a.2 ∉ rows from fun l => h ⟨b,l⟩),mul_zero,mul_zero]
    · rw [RectangleGap.outside b,zero_mul,mul_zero]),sum_product]
  simp only [RectangleGap.expand,expand]
  have r := GaussianMoment.value (by norm_num : (0:ℝ) < 2)
  have t := GaussianMoment.value (by norm_num : (0:ℝ) < 4)
  have u := GaussianMoment.value (by norm_num : (0:ℝ) < 5)
  have d : √4 = 2 := by norm_num
  have a : sign 2 = 1 := by
    rw [show (2:ℤ) = 1+1 by rfl,PlaneEnergy.sign_add,SpectralGap.sign_one]; norm_num
  norm_num [pairs,overlap,SpectralGap.sign_neg,SpectralGap.sign_zero,SpectralGap.sign_one,a,
    OpenHamiltonian.formula,radiusSq,r,t,u,d,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)]
  ring

theorem formula (w : ℕ) (J : ℝ) :
    amount 2 3 + 3 * (2*line w - 2*side 1) + 4*(J-c₁) = price w J := by
  have h := ground w
  have k : cost = 4*single - 16*(1-c₁) + 2*√2 := rfl
  rw [WallSpectrum.energy,k] at h
  rw [amount,pairs_cost,price]
  push_cast
  linarith only [h]

variable {w : ℕ} {p : Site} {D : Finset Site} {y : Config}

theorem eligible (t : 0 < w) (r : right w p.1) (n : ℕ) :
    alternating (phase w) (boxAt p 2 n) := by
  have l (i : Site) (e : i ∈ boxAt p 2 n) :
      neel i * spin i (phase w) = sign p.1 * run w p.1 := by
    rw [WallBox.column t]
    simp only [boxAt,mem_product,mem_Ico,Nat.cast_ofNat] at e
    rcases show i.1 = p.1 ∨ i.1 = p.1+1 by omega with v|v
    · rw [v]
    · rw [v,← (WallBox.adjacent t p.1).mpr r]
  exact fun i u j v => (l i u).trans (l j v).symm

theorem evaluate (t : 2 ≤ w) (J : ℝ) (s : right w p.1) (g : Agrees D (phase w) y)
    (f : reversal (phase w) y (boxAt p 2 3)) :
    difference J D (phase w) y = price w J := by
  have a : 0 < w := by omega
  rw [BlockEnergy.evaluate a (by decide : 0 < 2) (by decide : 0 < 3) J g f (eligible a s _),
    WallBox.two t J s]
  norm_num [formula]

end Dipolar.SixSpin
