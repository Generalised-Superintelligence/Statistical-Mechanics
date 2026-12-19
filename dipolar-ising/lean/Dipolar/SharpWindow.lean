module

public import Dipolar.LocalStability
public import Dipolar.SeamPrice
public import Dipolar.SymmetricTest
public import Dipolar.SupportMargin

/-!
# Optimal energy per bad window at the accumulation exchange

For squares of side n+1 the best constant is exactly 2(J-J*)/n
throughout 0 < J-J* ≤ 1/(68n). The stationary and finite-change
problems give the same value, even if the background is prescribed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Dipolar.Stationary Dipolar.PatternTable Dipolar.SpectralLaw
open Dipolar.OpenHamiltonian Dipolar.BlockTest Dipolar.PeriodizeChange
open Dipolar.PlaneEnergy (energy)
open Dipolar.CriticalField (minimum)
open Dipolar.Moments (threshold)
open Dipolar.FirstBand (s)
open Dipolar.EdgeInterpolation (base)

namespace Dipolar.SharpWindow

def price (n : ℕ) (J : ℝ) := 2 * (J-threshold) / n

def Allowed (n : ℕ) (J c : ℝ) :=
  ∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
    c * μ.real (bad (listed J) (box n)) ≤ energy μ J 0 - minimum J 0

def Local (n : ℕ) (J : ℝ) (x : Config) (c : ℝ) := DensityConverse.Test J c (listed J) n x

variable {J c : ℝ} {n : ℕ} {x : Config}

theorem small (p : 0 < n) (a : J-threshold ≤ 1 / (68*n)) :
    J < s 1 ∧ 2*(J-threshold)*n ≤ 1/34 := by
  have e : (1:ℝ) ≤ n := by exact_mod_cast p
  have b : 1 / (68 * (n:ℝ)) ≤ (1:ℝ)/68 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [e])
  have u : (0:ℝ) < n := by positivity
  have h := FirstPeierls.endpoint_bounds
  exact ⟨by linarith only [a,b,h.1,h.2],
    by linarith only [(le_div_iff₀ (by positivity)).mp a]⟩

theorem gap {μ : Measure Config} [IsProbabilityMeasure μ] (inv : Invariant μ) :
    (1/34) * SpectralGap.cost (pair μ) ≤ energy μ threshold 0 - base := by
  have m := TiltedHeat.lower inv (show LineGain.choice threshold 0 from Or.inl ⟨rfl,le_rfl⟩)
  rw [Plateau.matching] at m
  have t : (1:ℝ)/34 ≤ 9/160 - LineGain.gain threshold 0 :=
    by linarith only [LineGain.gain_bound (le_refl threshold) 0,StaggerBound.sharp_excess]
  have z := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)).trans (Corners.field inv)
  linarith only [m,mul_le_mul_of_nonneg_right t z]

theorem sharp_side {μ : Measure Config} [IsProbabilityMeasure μ] (inv : Invariant μ)
    (p : 0 < n) (l : threshold ≤ J) (k : 2*(J-threshold)*n ≤ 1/34) :
    price n J * μ.real (DiagonalPrice.misses n) ≤ energy μ J 0 - base := by
  have e : (0:ℝ) < n := by exact_mod_cast p
  have a := mul_le_mul_of_nonneg_left (SymmetricTest.upper inv p)
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr l)) e.le)
  refine a.trans ?_
  have h := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)).trans (Corners.field inv)
  have v := (mul_le_mul_of_nonneg_right k h).trans (gap inv)
  rw [DiagonalPrice.change μ J threshold,sq,mul_assoc (n:ℝ) _ (SpectralGap.cost _),
    ← mul_add,← mul_assoc,div_mul_cancel₀ _ e.ne']
  linarith only [v]

theorem patterns (l : threshold ≤ J) (r : J < s 1) :
    listed J = listed threshold ∧ minimum J 0 = base := by
  refine ⟨?_,(CriticalField.stripe_inf (ZeroField.selected l (FirstBand.lower_band r.le))).trans
    (FirstBand.one J)⟩
  rw [listed,listed,decide_eq_false l.not_gt,decide_eq_false (lt_irrefl _),
    ← ordinary (FirstBand.lower_band r.le),← ordinary (FirstBand.lower_band FirstBand.above.le),
    FirstPeierls.patterns r,FirstPeierls.patterns FirstBand.above]

theorem stationary (p : 0 < n) (l : threshold ≤ J)
    (a : J-threshold ≤ 1 / (68*n)) :
    IsGreatest {c | Allowed n J c} (price n J) := by
  obtain ⟨r,t⟩ := small p a
  obtain ⟨e,u⟩ := patterns l r
  constructor
  · intro μ pr inv
    rw [e,u]
    exact sharp_side inv p l t
  · intro c v
    by_contra! z
    obtain ⟨μ,pr,inv,d⟩ := SeamPrice.strict p l z
    have m := v μ pr inv
    rw [e,u] at m
    exact m.not_gt d

theorem admissible (l : threshold ≤ J) (r : J < s 1) (k : listed J x) (h : 0 < c)
    (t : Allowed n J c) : Local n J x c := by
  have g : ClosedUnderShifts (listed J) := PatternTable.closed _ _
  have e : Exact J (minimum J 0) (listed J) :=
    fun μ pr inv => ((GroundStates.rows J).2.2.2.2 μ pr inv).2.mpr
  have w : Repeats x := by
    rw [listed,decide_eq_false l.not_gt,← ordinary (FirstBand.lower_band r.le)] at k
    exact StripePeierls.periodic k
  intro F y v
  have f := PeriodizeChange.finite g k v (box n)
  refine ⟨f,?_⟩
  have m := PeriodizeChange.lower g e k w v h t (A:=f.toFinset) fun _ u => f.mem_toFinset.mp u
  rw [← Set.ncard_coe_finset,Set.Finite.coe_toFinset] at m
  exact m

theorem necessary (k : listed J x) (h : 0 < c) (t : Local n J x c) : Allowed n J c := by
  intro μ pr inv
  apply DensityConverse.converse h t _ inv
  simpa only [shift_zero] using (GroundStates.rows J).2.2.2.1 x k (fun _ => 0)

theorem finite_changes (p : 0 < n) (l : threshold < J)
    (a : J-threshold ≤ 1 / (68*n)) (k : listed J x) :
    IsGreatest {c | Local n J x c} (price n J) := by
  have v := stationary p l.le a
  have h : 0 < price n J := div_pos (mul_pos (by norm_num) (sub_pos.mpr l)) (by positivity)
  refine ⟨admissible l.le (small p a).1 k h v.1,fun c u => ?_⟩
  rcases le_or_gt c 0 with r|r
  · exact r.trans h.le
  · exact v.2 (necessary k r u)

end Dipolar.SharpWindow
