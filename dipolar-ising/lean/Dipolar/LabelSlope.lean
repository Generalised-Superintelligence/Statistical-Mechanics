module

public import Dipolar.SpinTable
public import Thermal.TwoSignals

/-!
# Exchange slope on each of the two classes of labels

Two averages have different periods. Invariance of the tiled law
lets us read the common two-width cell before taking its expectation.
In particular no divisibility relation between the two periods is needed.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Dipolar.PlaneKernel Dipolar.Stationary Dipolar.TiledSquare
open Dipolar.GibbsEnergy Dipolar.GibbsStability Dipolar.PatternTable Dipolar.SpinTable
open Thermal.SquareSignal Thermal.Patterns Thermal.StripeSignal Thermal.TwoSignals
open Thermal.Crossing (separation)
open scoped Classical

namespace Dipolar.LabelSlope

variable {μ : Measure Config} [IsProbabilityMeasure μ] {h n : ℕ} {t : Bool} {x : Config}

def slope (μ : Measure Config) := pair μ (1,0) + pair μ (0,1)

theorem bond (x : Config) (i z : Plane) : Thermal.Cuts.pair (state x) i (i-z) =
    spin (point i) x * spin (point (i-z)) x := by
  have e (a : Plane) : spin (point a) x = Thermal.Cuts.sign (state x) a := by
    simpa only [unpack] using GibbsEnergy.sign a (state x)
  rw [Thermal.Cuts.pair,e,e]

theorem step_int (i : Plane) :
    Integrable (fun x => signal (state x) i) μ := by
  simp only [signal,bond]
  exact (integrable_finsetSum _ (fun _ _ => pair_int ..)).div_const _

theorem step (u : Invariant μ) (i : Plane) :
    (∫ x, signal (state x) i ∂μ) = slope μ := by
  simp only [signal,bond]
  rw [integral_div,integral_finsetSum _ (fun _ _ => pair_int ..)]
  have e (z : Plane) : point (i-z) - point i = -point z := by rw [map_sub]; abel
  simp only [centered u,e,Stationary.even u]
  unfold steps
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [map_neg,Stationary.even u]
  change (pair μ (1,0) + (pair μ (1,0) + (pair μ (0,1) + pair μ (0,1)))) / 2 = _
  unfold slope
  ring

theorem mean (u : Invariant μ) (k : ℕ) (p : 0 < k) :
    (∫ x, Thermal.LocalSignal.read k (state x) ∂μ) = slope μ := by
  unfold Thermal.LocalSignal.read Thermal.ExchangeBox.average
  rw [integral_div,integral_finsetSum _ (fun _ _ => step_int _)]
  simp only [step u,sum_const,card_univ,nsmul_eq_mul]
  let : NeZero k := ⟨p.ne'⟩
  exact mul_div_cancel_left₀ _ (by positivity)

theorem moved (x : Config) (a : Site) : state (shift a x) = move (state x) (point.symm a) := by
  apply GibbsStripes.unique
  rw [GibbsStripes.translate,point.apply_symm_apply,unpack,unpack]

theorem fixed (r : tile n x = x) (p : 0 < h) {v : ℝ}
    (e : ∀ i, Thermal.LocalSignal.read (period h) (move (state x) i) = v) :
    slope (law n x) = v := by
  rw [← mean (invariant n x) _ (period_pos p),integrate]
  simp only [r,moved,e,sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (area_pos n).ne'

abbrev Labels (h : ℕ) (t : Bool) := {x // listed (exchange t h) x}

def kind (q : Labels h t) := decide (orbit (h+1) t (state q.val))

def rep (p : 0 < h) (t : Bool) (i : Bool) : Labels h t :=
  if i then ⟨config (stripe (h+1) t),(patterns p t _).mpr (Or.inr (reference ..))⟩
  else ⟨config (stripe h t),(patterns p t _).mpr (Or.inl (reference ..))⟩

theorem members (p : 0 < h) (q : Labels h t) : both h t (state q.val) :=
  (patterns p t _).mp (by rw [unpack]; exact q.property)

theorem right (p : 0 < h) (t : Bool) : Function.RightInverse (rep p t) kind := by
  intro i
  cases i
  · simp [kind,rep,pack,Thermal.TwoSignals.distinct p (reference h t)]
  · simp [kind,rep,pack,reference]

theorem formula (p : 0 < h) (q : Labels h t) (r : tile n q.val = q.val) :
    slope (law n q.val) = value h t + separation h * CellShift.flag (kind q) := by
  rcases members p q with a|a
  · rw [fixed r p (fun i => lower p (translates a i))]
    simp [kind,CellShift.flag,Thermal.TwoSignals.distinct p a]
  · rw [fixed r p (fun i => upper p (translates a i))]
    have d : value (h+1) t - value h t = separation h := gap p t
    simp [kind,CellShift.flag,a]
    linarith

end Dipolar.LabelSlope
