module

public import Thermal.BlockAverage
public import Thermal.SignalCovariance

/-!
# From cell correlations to block fluctuations

It suffices to estimate the correlation of one reference cell with
the block average. A second-moment comparison avoids estimating the
correlation of each pair of translated cells separately.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Thermal.Grid Thermal.SquareSignal Thermal.Pure
open Thermal.PeriodicDefects Thermal.LocalSignal Thermal.TiltedDensity
open Thermal.SignalVariance Thermal.StationaryResponse Thermal.Patterns
open Thermal.SignalCovariance Thermal.SignalField Thermal.ResponseLayer Thermal.BlockAverage

namespace Thermal.CellFluctuation

variable {h k : ℕ} {t : Bool} {μ : Law Plane}

theorem short (h : ℕ) (i : Box 2 k) :
    (distance (h • loc i) : ℝ) ≤ 2 * (k * h : ℝ) := by
  have a (u : Fin 2) : ((h • loc i) u).natAbs ≤ h*k := by
    simp only [Pi.smul_apply,loc,nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left h (i u).isLt.le
  have w := Nat.add_le_add (a 0) (a 1)
  rw [distance]
  have z : h*k + h*k = 2 * (k*h) := by ring
  exact_mod_cast w.trans_eq z

def pairMean (μ : Law Plane) (h k : ℕ) (t : Bool) :=
  ∫ x, sample h t 0 x * (read (k*period h) x - middle h t) ∂(μ : Measure State)

theorem compare (μ : Law Plane) (h k : ℕ) (t : Bool) :
    2 * pairMean μ h k t - moment μ h t 0 ≤ variance μ (middle h t) (k*period h) := by
  let f := sample h t 0
  let g := fun x => read (k*period h) x - middle h t
  have c : Continuous g := (LocalSignal.cont _).sub continuous_const
  let u := (μ : Measure State)
  have a : Integrable (fun x => f x * g x) u :=
    (f.continuous.mul c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have b : Integrable (fun x => f x * f x) u :=
    (f.continuous.mul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have w : Integrable (fun x => g x ^ 2) u :=
    (c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have r (x) : 2 * (f x * g x) - f x * f x ≤ g x ^ 2 := by nlinarith only [sq_nonneg (f x-g x)]
  have z := integral_mono ((a.const_mul 2).sub b) w r
  simp only [Pi.sub_apply] at z
  rw [integral_sub (a.const_mul 2) b,integral_const_mul] at z
  exact z

theorem total (p : 0 < k) (μ : Law Plane) (h : ℕ) (t : Bool) :
    ∑ i : Box 2 k, moment μ h t (period h • loc i) = number k * pairMean μ h k t := by
  let f := sample h t 0
  let g := fun i : Box 2 k => sample h t (period h • loc i)
  let u := (μ : Measure State)
  have c (i) : Integrable (fun x => f x * g i x) u :=
    (f.continuous.mul (g i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∑ i, ∫ x, f x * g i x ∂u) = _
  rw [← integral_finsetSum _ (f := fun i x => f x * g i x) (fun i _ => c i),
    pairMean,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [← Finset.mul_sum]
  have r : (∑ i, g i x) = number k * (read (k*period h) x - middle h t) :=
    BlockAverage.sum p _ _ _
  rw [r]
  exact mul_left_comm ..

theorem start (μ : Law Plane) (h : ℕ) (t : Bool) :
    variance μ (middle h t) (period h) = moment μ h t 0 := by
  unfold variance moment means
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (read (period h) x - middle h t)^2 = BlockAverage.cell (middle h t) (period h) 0 x *
    BlockAverage.cell (middle h t) (period h) 0 x
  rw [BlockAverage.at_zero,sq]

theorem fluctuation (p : 0 < h) (t : Bool) (r : 0 < k) (inv : Invariant μ) :
    |variance μ (middle h t) (k*period h) - level h| ≤
    (48 + 128 * ((k:ℝ) * period h)) * chance μ (both h t) (window h) 0 := by
  let a := chance μ (both h t) (window h) 0
  have pos : 0 ≤ a := measureReal_nonneg
  have v : 0 ≤ (k:ℝ) * period h * a := mul_nonneg (by positivity) pos
  have b (i : Box 2 k) : level h - (16+64*((k:ℝ)*period h))*a ≤
      moment μ h t (period h • loc i) := by
    have u := (abs_le.mp (telescope p t inv (period h • loc i))).1
    have y := mul_le_mul_of_nonneg_right (short (period h) i) pos
    unfold a at *
    linarith only [u,y]
  have e : level h - (16+64*((k:ℝ)*period h))*a ≤ pairMean μ h k t := by
    apply le_of_mul_le_mul_left _ (BlockAverage.positive r)
    rw [← total r]
    simpa only [sum_const,card_univ,nsmul_eq_mul,number] using
      sum_le_sum (s := univ) (fun i _ => b i)
  have z := (abs_le.mp (origin p t μ)).2
  have q := BlockAverage.nonneg μ (period h) k
  rw [BlockAverage.split r inv _ (middle h t),start] at q
  rw [abs_le]
  unfold a at *
  constructor <;> linarith only [compare μ h k t,e,z,pos,v,q]

end Thermal.CellFluctuation
