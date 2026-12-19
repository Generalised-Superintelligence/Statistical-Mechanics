module

public import Dipolar.WallShapes

/-!
# The second checkerboard excitation and the exceptional cutoff
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.PlaneKernel Dipolar.Stationary Dipolar.FiniteChange
open Dipolar.RectangleFlip Dipolar.TiedBackground Dipolar.PatternTable Dipolar.WallProfile
open Dipolar.WallSpectrum (energy rate)
open Dipolar.GibbsStability (exchange)
open Dipolar.WallIsolation (anchor)
open Dipolar.SixSpin (price)
open scoped Classical
open Dipolar.WallShapes (rows level)
open Dipolar.StrongPlaquette Dipolar.ReversalEnergy
open Dipolar.WallSeries (line)
open Dipolar.RectangleSplit (side)
open Dipolar.CheckerSelection (cost)
namespace Dipolar.ExceptionalHeights

variable {h w n : ℕ} {D : Finset Site} {y : Config} {Y : ℝ}

theorem tall (a : 0 < w) (b : 2 ≤ h) (l : 4 ≤ n) :
    energy w + 2*rate w (exchange true h) ≤ amount 2 n + n * (2*line w - 2*side 1) +
      4*(exchange true h-c₁)*(2*(n:ℝ)-2-n) := by
  have t : (4:ℝ) ≤ n := by exact_mod_cast l
  have p := WallSpectrum.positive a b
  have u := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ (n:ℝ)-2 by linarith)
    (le_trans (by norm_num) p.le)
  rw [WallSpectrum.double]
  linarith only [u,SideGap.minimum (by omega : 2 ≤ n),
    CornerIntegral.minimum (by decide : 0 < 2) (by omega : 0 < n)]

theorem through (b : 2 ≤ h) (v : w = h ∨ w = h+1)
    (r : Y ≤ cost + 46/1000) (t : Y ≤ energy w + 2*rate w (exchange true h))
    (g : Agrees D (phase w) y) (z : y ≠ phase w)
    (d : difference (exchange true h) D (phase w) y < Y) :
    ∃ k i, anchor w i ∧ y = WallShapes.flip (phase w) i k := by
  have p : 2 ≤ w := by omega
  have a := (GibbsStability.widths (by omega : 0 < h) true).mpr v
  have k : family true (exchange true h) (phase w) :=
    ⟨w,a,(GibbsStripes.shape a.1 true _).mpr (Thermal.Patterns.reference _ _)⟩
  have l := d.trans_le (r.trans (by linarith only [AxisCutoff.cutoff] : cost+46/1000 ≤ 36/25))
  obtain ⟨i,m,n,u,s,f,j⟩ := StaggeredReduction.rectangle a k g z l
  rw [BlockEnergy.evaluate (by omega : 0 < w) u s _ g f j] at d
  rcases WallBox.shape p u s j with rfl|⟨rfl,q⟩
  · push_cast at d
    exact False.elim ((d.trans_le r).not_ge (ThinCost.one p b s _).le)
  rw [WallBox.two p _ q] at d
  push_cast at d
  by_cases e : n = 1
  · subst n
    push_cast at d
    linarith only [d,r,ThinCost.horizontal p b]
  by_cases e₂ : n = 2
  · subst n
    exact ⟨false,i,q,WallShapes.equal (k := false) f⟩
  by_cases e₃ : n = 3
  · subst n
    exact ⟨true,i,q,WallShapes.equal (k := true) f⟩
  exact False.elim ((d.trans_le t).not_ge (tall (by omega : 0 < w) b (by omega : 4 ≤ n)))

theorem second (a : 3 ≤ w) (b : 2 ≤ h) (v : w = h ∨ w = h+1)
    (g : Agrees D (phase w) y) (z : y ≠ phase w)
    (d : difference (exchange true h) D (phase w) y < price w (exchange true h) + 7/1000) :
    ∃ k i, anchor w i ∧ y = WallShapes.flip (phase w) i k ∧
      difference (exchange true h) D (phase w) y = level w (exchange true h) k := by
  obtain ⟨k,i,r,e⟩ := through b v (SixBounds.below_thin a (by omega : 0 < h)).le
    (SixBounds.below_tall (by omega : 0 < w) b).le g z d
  exact ⟨k,i,r,e,WallShapes.evaluate (by omega) _ r g e⟩

theorem exceptional (g : Agrees D (phase 3) y) (z : y ≠ phase 3)
    (d : difference (exchange true 2) D (phase 3) y ≤ energy 2) :
    ∃ k i, anchor 3 i ∧ y = WallShapes.flip (phase 3) i k ∧
      difference (exchange true 2) D (phase 3) y = level 3 (exchange true 2) k := by
  have u := lt_min (by rw [SixBounds.second]; norm_num : energy 2 < cost + 46/1000)
    SixBounds.exceptional
  obtain ⟨k,i,r,e⟩ := through (by decide : 2 ≤ 2) (.inr rfl) (min_le_left ..)
    (min_le_right ..) g z (d.trans_lt u)
  exact ⟨k,i,r,e,WallShapes.evaluate (by decide) _ r g e⟩

end Dipolar.ExceptionalHeights
