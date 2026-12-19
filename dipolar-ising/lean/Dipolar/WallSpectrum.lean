module

public import Dipolar.ThinCost

/-!
# Excitation energies above the first staggered tie

Two boundary columns have a strictly positive cost per extra
row. The bound is independent of the two widths at the tie.
-/

@[expose] public section
noncomputable section
open Finset Dipolar.PlaneKernel Dipolar.PlaneEnergy Dipolar.Stationary
open Dipolar.StrongPlaquette Dipolar.RectangleFlip Dipolar.FiniteChange
open Dipolar.TiedBackground Dipolar.PatternTable Dipolar.WallProfile
open Dipolar.ReversalEnergy Dipolar.OpenHamiltonian Dipolar.Corners
open Dipolar.IntervalPairs (pairs overlap)
open Dipolar.RectangleSplit (side)
open Dipolar.CornerIntegral (corner)
open Dipolar.SpectralGap (sign)
open Dipolar.Periodization (kernel)
open Dipolar.PhysicalMix
open Dipolar.WallSeries (line)
open Dipolar.CheckerSelection (cost)
open MeasureTheory
namespace Dipolar.WallSpectrum

def energy (w : ℕ) := cost + 4 * (line w - side 1)
def rate (w : ℕ) (J : ℝ) := 2 * line w + 4 * (J - kernel true 1)

variable {w h n : ℕ} {p : Site} {D : Finset Site} {y : Config}

theorem decrease (t : 0 < w) : energy (w+1) < energy w := by
  unfold energy
  linarith only [WallOrder.decrease t]

theorem upper (t : 2 ≤ w) : energy w ≤ cost := by
  unfold energy
  linarith only [WallOrder.upper t]

theorem cutoff (t : 2 ≤ w) : energy w + 46/1000 < 36/25 := by
  linarith only [upper t,AxisCutoff.cutoff]

theorem positive (t : 0 < w) (v : 2 ≤ h) :
    46/1000 < rate w (GibbsStability.exchange true h) := by
  unfold rate
  linarith only [WallOrder.positive t,WallMargin.above v]

theorem identity : side 2 - 2 * side 1 = 4 * (c₁ - kernel true 1) := by
  have e : kernel true 1 = ∫ p, amplitude true p ∂law true := by simpa using representation true 0
  have j : 2 * SideSum.total 1 - SideSum.total 2 = kernel true 1 := by
    rw [SideTransform.representation,SideTransform.representation,e,← integral_const_mul,
      ← integral_sub ((SideTransform.finite 1).const_mul 2) (SideTransform.finite 2)]
    apply integral_congr_ae
    filter_upwards [valid true] with p v
    have l := v.2.1
    unfold SideTransform.value SideTransform.poly
    field_simp
    ring
  rw [SideSum.sum (by decide : 0 < 2),SideSum.sum (by decide : 0 < 1)]
  linarith only [j]

theorem double (w n : ℕ) (J : ℝ) :
    amount 2 n + n * (2 * line w - 2 * side 1) + 4 * (J-c₁) * (2 * (n:ℝ)-2-n) =
      energy w + ((n:ℝ)-2)*rate w J + 2*(side n-side 2) +
        2*(corner 2 n - corner 2 2) := by
  rw [RectangleSplit.split,energy,← RectangleGap.square,RectangleSplit.split,rate]
  push_cast
  linear_combination ((n:ℝ)-2) * identity

theorem square (t : 2 ≤ w) (J : ℝ) (s : right w p.1) (g : Agrees D (phase w) y)
    (f : reversal (phase w) y (BlockDefect.patch p)) :
    difference J D (phase w) y = energy w := by
  have a : 0 < w := by omega
  have b := WallBox.eligible a s
  rw [← FirstExcitation.box] at f b
  rw [BlockEnergy.evaluate a (by decide : 0 < 2) (by decide : 0 < 2) J g f b,WallBox.two t J s]
  push_cast
  simpa using double w 2 J

theorem tall (t : 0 < w) (b : 2 ≤ h) (l : 3 ≤ n) :
    energy w + 46/1000 < amount 2 n + n * (2 * line w - 2 * side 1) +
      4 * (GibbsStability.exchange true h-c₁) * (2 * (n:ℝ)-2-n) := by
  have a : (3:ℝ) ≤ n := by exact_mod_cast l
  have e := positive t b
  have u := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (n:ℝ)-2 by linarith)
    (le_trans (by norm_num) e.le)
  rw [double]
  linarith only [e,u,SideGap.minimum (by omega : 2 ≤ n),
    CornerIntegral.minimum (by decide : 0 < 2) (by omega : 0 < n)]

theorem rest {m : ℕ} (t : 2 ≤ w) (b : 2 ≤ h) (u : 0 < m) (v : 0 < n)
    (g : Agrees D (phase w) y) (f : reversal (phase w) y (boxAt p m n))
    (a : alternating (phase w) (boxAt p m n))
    (e : ¬∃ i : Site, right w i.1 ∧ y = BlockDefect.flip (phase w) i) :
    energy w + 46/1000 < difference (GibbsStability.exchange true h) D (phase w) y := by
  rw [BlockEnergy.evaluate (by omega : 0 < w) u v _ g f a]
  rcases WallBox.shape t u v a with rfl|⟨rfl,s⟩
  · push_cast
    exact lt_of_le_of_lt (add_le_add_left (upper t) _) (ThinCost.one t b v _)
  rw [WallBox.two t _ s]
  by_cases z : n = 2
  · subst n
    rw [FirstExcitation.box] at f
    exact False.elim (e ⟨p,s,FirstExcitation.identify f⟩)
  by_cases k : n = 1
  · subst n
    push_cast
    linarith only [upper t,ThinCost.horizontal t b]
  push_cast
  exact tall (by omega) b (by omega)

end Dipolar.WallSpectrum
