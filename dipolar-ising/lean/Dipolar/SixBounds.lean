module

public import Dipolar.SixSpin
public import Dipolar.CubeBounds

/-!
# Ordering and separation of checkerboard wall energies
-/

@[expose] public section
noncomputable section
open Real Finset Dipolar.PlaneKernel Dipolar.Stationary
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
open Dipolar.SixSpin (price)
open Dipolar.StaggeredMargin (line_bounds)
namespace Dipolar.SixBounds

variable {w h : ℕ}

theorem second : energy 2 = cost := by
  simp [WallSpectrum.energy,WallOrder.two]

private lemma third : 399/100 * kernel true 3 ≤ line 3 ∧ line 3 ≤ 4 * kernel true 3 := by
  simpa only [Nat.cast_ofNat] using line_bounds (by decide : 2 ≤ 3)

theorem tiny (a : 3 ≤ w) : line w < 88/100000 := by
  induction w, a using Nat.le_induction with
  | base => linarith only [third.2, WallConstants.third]
  | succ w a ih => exact (WallOrder.decrease (by omega : 0 < w)).trans ih

theorem distance (a : 3 ≤ w) : energy w + 94/1000 < energy 2 := by
  rw [SixSpin.ground,SixSpin.ground]
  linarith only [tiny a,(line_bounds (by decide : 2 ≤ 2)).1,WallConstants.second]

theorem close (b : 3 ≤ h) : energy h < energy (h+1) + 4/1000 := by
  rw [SixSpin.ground,SixSpin.ground]
  linarith only [tiny b,WallOrder.positive (by omega : 0 < h+1)]

theorem lower (a : 0 < w) : 5/4 < energy w := by
  have r : 14142/10000 ≤ √2 := GaussianMoment.lower (by norm_num)
  rw [SixSpin.ground]
  linarith only [CubeBounds.enclosure.1,r,WallOrder.positive a]

theorem gap (a : 0 < w) (b : 2 ≤ h) :
    energy w + 46/1000 < price w (exchange true h) := by
  have e := WallSpectrum.tall a b (by decide : 3 ≤ 3)
  norm_num [SixSpin.formula] at e
  linarith only [e]

private lemma envelope (w : ℕ) (J : ℝ) :
    price w J - energy w < -16744/10000 + 4*J + 2*line w := by
  have r : √2 ≤ 14143/10000 := GaussianMoment.upper (by norm_num) (by norm_num)
  have t : 2236/1000 ≤ √5 := GaussianMoment.lower (by norm_num)
  rw [SixSpin.excess]
  linarith only [CubeBounds.enclosure.2,r,t]

theorem below_square : price 3 (exchange true 2) < energy 2 := by
  have a : 3 ≤ (3:ℕ) := le_rfl
  linarith only [envelope 3 (exchange true 2),distance a,tiny a,
    StaggeredMargin.net.2, StaggeredMargin.first,StaggerBound.second_sharp]

theorem below_thin (a : 3 ≤ w) (b : 0 < h) :
    price w (exchange true h) + 7/1000 < cost + 46/1000 := by
  rw [← second]
  linarith only [envelope w (exchange true h),distance a,tiny a,WallMargin.below b]

theorem below_tall (a : 0 < w) (b : 2 ≤ h) :
    price w (exchange true h) + 7/1000 < energy w + 2*rate w (exchange true h) := by
  rw [WallSpectrum.rate]
  linarith only [envelope w (exchange true h),WallOrder.positive a,
    WallMargin.above b,StaggeredMargin.first]

/-- The leading second harmonic cancels, so the third harmonic alone gives
a positive margin above the last retained excitation. -/
theorem cancellation :
    energy 2 + 5 * kernel true 3 < energy 3 + 2*rate 3 (exchange true 2) := by
  have t := third
  have k : 0 < kernel true 3 := by
    linarith only [t.2,WallOrder.positive (by decide : 0 < 3)]
  rw [SixSpin.ground,SixSpin.ground,WallSpectrum.rate]
  have t₂ := (line_bounds (by decide : 2 ≤ 2)).2
  push_cast at t₂
  linarith only [StaggeredMargin.net.1,t₂,t.1,k]

theorem exceptional : energy 2 < energy 3 + 2*rate 3 (exchange true 2) := by
  linarith only [cancellation,third.2,
    WallOrder.positive (by decide : 0 < 3)]

end Dipolar.SixBounds
