module

public import Thermal.VarianceCriterion

/-!
# Exact subdivision of the block variance

For a stationary law, enlarging a square by an integer factor removes
precisely the mean squared differences between subcell readings and
the reading on the parent. This identity uses neither independence
nor a decay hypothesis.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Thermal.Grid Thermal.SquareSignal Thermal.Pure
open Thermal.PeriodicDefects Thermal.LocalSignal Thermal.TiltedDensity
open Thermal.SignalVariance Thermal.StationaryResponse Thermal.Patterns

namespace Thermal.BlockAverage

def cell (m : ℝ) (n : ℕ) (a : Plane) (x : State) :=
  read n (move x a) - m

def number (k : ℕ) := (Fintype.card (Box 2 k) : ℝ)

variable {n k : ℕ} {μ : Law Plane}

theorem positive (h : 0 < k) : 0 < number k := by
  rw [number,count]
  positivity

theorem cont (m : ℝ) (n : ℕ) (a : Plane) : Continuous (cell m n a) :=
  ((LocalSignal.cont n).comp (TranslationAverage.cont a)).sub continuous_const

theorem at_zero (m : ℝ) (n : ℕ) (x : State) : cell m n 0 x = read n x - m := by
  rw [cell,show move x 0 = x from funext fun i => by simp [move]]

theorem square (inv : Invariant μ) (m : ℝ) (n : ℕ) (a : Plane) :
    (∫ x, cell m n a x ^ 2 ∂(μ : Measure State)) = variance μ m n := by
  have c : Continuous (fun x => (read n x - m)^2) :=
    ((LocalSignal.cont _).sub continuous_const).pow _
  exact fixed_of_invariant inv a _ c

theorem sum (p : 0 < k) (n : ℕ) (m : ℝ) (x : State) :
    ∑ i : Box 2 k, cell m n (n • loc i) x = number k * (read (k*n) x - m) := by
  unfold cell LocalSignal.read ExchangeBox.average
  simp only [CellAverage.signal_move]
  rw [sum_sub_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul,
    sum_tile]
  simp_rw [Periodic.tile_site]
  unfold number
  rw [mul_sub,count,count,count,Nat.cast_mul,mul_pow]
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]

def loss (μ : Law Plane) (n k : ℕ) :=
  (∑ i : Box 2 k, ∫ x, (cell 0 n (n • loc i) x - read (k*n) x)^2 ∂(μ : Measure State)) / number k

theorem nonneg (μ : Law Plane) (n k : ℕ) : 0 ≤ loss μ n k :=
  div_nonneg (sum_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _))
    (by unfold number; positivity)

theorem identity (p : 0 < k) (n : ℕ) (m : ℝ) (x : State) :
    (∑ i : Box 2 k, (cell 0 n (n • loc i) x - read (k*n) x)^2) =
    (∑ i : Box 2 k, (cell m n (n • loc i) x)^2) - number k * (read (k*n) x - m)^2 := by
  let y := read (k*n) x - m
  have h (i : Box 2 k) : (cell 0 n (n • loc i) x - read (k*n) x)^2 =
      (cell m n (n • loc i) x)^2 - (cell m n (n • loc i) x)*(2*y) + y^2 := by
    unfold cell y; ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,sum p,sum_const,card_univ,nsmul_eq_mul]
  unfold y number
  ring

theorem split (p : 0 < k) (inv : Invariant μ) (n : ℕ) (m : ℝ) :
    loss μ n k = variance μ m n - variance μ m (k*n) := by
  let f (i : Box 2 k) (x : State) := (cell 0 n (n • loc i) x - read (k*n) x)^2
  let g (i : Box 2 k) (x : State) := (cell m n (n • loc i) x)^2
  let t (x : State) := (read (k*n) x - m)^2
  let u := (μ : Measure State)
  have cf (i) : Continuous (f i) := ((cont ..).sub (LocalSignal.cont _)).pow _
  have cg (i) : Continuous (g i) := (cont ..).pow _
  have ct : Continuous t := ((LocalSignal.cont _).sub continuous_const).pow _
  have fi (i) : Integrable (f i) u := (cf i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have gi (i) : Integrable (g i) u := (cg i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ti : Integrable t u := ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (x) : ∑ i, f i x = (∑ i, g i x) - number k * t x := identity p n m x
  change (∑ i, ∫ x, f i x ∂u) / number k = _
  rw [← integral_finsetSum _ (fun i _ => fi i)]
  simp_rw [e]
  rw [integral_sub (integrable_finsetSum _ (fun i _ => gi i)) (ti.const_mul _),
    integral_finsetSum _ (fun i _ => gi i),integral_const_mul]
  have a (i) : (∫ x, g i x ∂u) = variance μ m n := square inv _ _ _
  simp_rw [a]
  rw [sum_const,card_univ,nsmul_eq_mul,div_eq_iff (positive p).ne']
  change number k * variance μ m n - number k * variance μ m (k*n) = _
  ring

end Thermal.BlockAverage
