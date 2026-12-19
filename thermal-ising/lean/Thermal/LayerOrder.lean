module

public import Thermal.ResponseLayer

/-!
# Local phase fractions inside the response interval

Use the reference on the side toward which the exchange has moved.
While the observed response lies between the two periodic signals,
the retained exchange contribution has a nonnegative sign. No loss
in the defect exponent is needed, even at a moving exchange.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Thermal.Specification Thermal.SquareSignal Thermal.Pure
open Thermal.Patterns Thermal.StripeSignal Thermal.PeriodicDefects Thermal.LocalSignal
open Thermal.WindowTest Thermal.TwoSignals Thermal.TiltedDensity Thermal.StationaryResponse
open Thermal.ResponseLayer
open Thermal.Crossing (separation)

namespace Thermal.LayerOrder

variable {h : ℕ} {t : Bool} {J K β κ : ℝ} {S : Finset Plane} {μ : Law Plane}

def Between (h : ℕ) (t : Bool) (μ : Law Plane) :=
  value h t ≤ response μ ∧ response μ ≤ value (h+1) t

theorem center (p : 0 < h) (b : response μ = middle h t) : Between h t μ := by
  have g : value (h+1) t - value h t = separation h := gap p t
  unfold Between
  rw [b,middle]
  constructor <;> linarith only [g,TwoSignals.positive p]

theorem reserve (p : 0 < h) (cost : Price h t J S κ) (temp : 0 < β)
    (law : At β K μ) (b : Between h t μ) {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ κ) :
    u * chance μ (both h t) (neighborhood h S) 0 ≤ CodedPressure.rate β (κ-u) := by
  have a (q : State) (k : both h t q) :=
    TiltedDensity.estimate temp (period_pos p) k (fun _ f => common p f)
      (S := neighborhood h S) cost lo hi law.1 law.2
  cases le_total K J with
  | inl e =>
    have z := a (stripe h t) (Or.inl (reference h t))
    change _ + (K-J) * (read _ _ - _) ≤ _ at z
    rw [lower p (reference h t)] at z
    exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr e) (sub_nonpos.mpr b.1))).trans z
  | inr e =>
    have z := a (stripe (h+1) t) (Or.inr (reference (h+1) t))
    change _ + (K-J) * (read _ _ - _) ≤ _ at z
    rw [upper p (reference (h+1) t)] at z
    exact (le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr e) (sub_nonneg.mpr b.2))).trans z

theorem density (p : 0 < h) (cost : Price h t J S κ) (temp : 0 < β)
    (law : At β K μ) (b : Between h t μ) :
    chance μ (both h t) (neighborhood h S) 0 ≤ exp (1-β*κ) := by
  rcases le_total (1/β) κ with hi|hi
  · have r := (reserve p cost temp law b (by positivity : 0 ≤ 1/β) hi).trans
      (CodedPressure.exponential temp _)
    rw [show -(β*(κ-1/β)) = 1-β*κ by field_simp; ring] at r
    field_simp at r
    exact r
  · have a : β*κ ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ temp).mp hi
    exact measureReal_le_one.trans (one_le_exp (sub_nonneg.mpr a))

theorem value_bound (p : 0 < h) (t : Bool) : |value h t| ≤ 2 := by
  rw [← lower p (reference h t)]
  exact two (period_pos p) _

theorem narrow (p : 0 < h) (t : Bool) (S : Finset Plane) (x : State) :
    |separation h * failed (orbit h t) (neighborhood h S) 0 x -
      (read (period h) x - value h t)| ≤
    4 * failed (both h t) (neighborhood h S) 0 x := by
  have g : value (h+1) t - value h t = separation h := gap p t
  by_cases a : (0:Plane) ∈ defects (both h t) (neighborhood h S) x
  · have w : (0:Plane) ∈ defects (orbit h t) (neighborhood h S) x :=
      fun y u => a y (Or.inl u)
    rw [show failed _ _ _ x = 1 from (ite_eq_left w : failed (orbit h t) _ _ x = _),
      show failed _ _ _ x = 1 from (ite_eq_left a : failed (both h t) _ _ x = _),
      mul_one,mul_one,← g,sub_sub_sub_cancel_right]
    exact (abs_sub _ _).trans (by linarith only [value_bound (Nat.succ_pos h) t,two (period_pos p) x])
  · obtain ⟨y,u,e⟩ := good a
    have f := local_read (n := period h) (x := x) (q := y)
      (fun i hi => e i (Finset.mem_union_right _ hi))
    rw [show failed (both h t) (neighborhood h S) 0 x = 0 by simp [failed,a],mul_zero,f]
    rcases u with z|z
    · have r : (0:Plane) ∉ defects (orbit h t) (neighborhood h S) x := by
        intro bad
        obtain ⟨i,l,m⟩ := bad y z
        exact m (by rw [add_zero,e i l])
      simp [failed,r,lower p z]
    · have r : (0:Plane) ∈ defects (orbit h t) (neighborhood h S) x := by
        by_contra k
        obtain ⟨w,l,d⟩ := good k
        have b := local_read (n := period h) (x := x) (q := w)
          (fun i hi => d i (Finset.mem_union_right _ hi))
        rw [f,upper p z,lower p l] at b
        linarith only [b,g,TwoSignals.positive p]
      simp [failed,r,upper p z,g]

/-- A bounded function supported on failed tests has a small mean. -/
theorem rare {P : State → Prop} {f : State → ℝ} {c : ℝ} (μ : Law Plane)
    (a : Continuous f) (l : ∀ x, |f x| ≤ c * failed P S 0 x) :
    |∫ x, f x ∂(μ : Measure State)| ≤ c * chance μ P S 0 := by
  have left := a.abs.integrable_of_hasCompactSupport
    (μ := (μ : Measure State)) (HasCompactSupport.of_compactSpace _)
  have right := ((WindowTest.continuous P S 0).integrable_of_hasCompactSupport
    (μ := (μ : Measure State)) (HasCompactSupport.of_compactSpace _)).const_mul c
  have b := integral_mono left right l
  rw [integral_const_mul,PeriodicDefects.expectation] at b
  exact (abs_integral_le_integral_abs ..).trans b

theorem proportion (p : 0 < h) (cost : Price h t J S κ) (temp : 0 < β)
    (law : At β K μ) (b : Between h t μ) :
    |separation h * chance μ (orbit h t) (neighborhood h S) 0 -
      (response μ - value h t)| ≤ 4 * exp (1-β*κ) := by
  have a := WindowTest.continuous (orbit h t) (neighborhood h S) 0
  have c := LocalSignal.cont (period h)
  have v := rare μ (f := fun x => separation h * failed (orbit h t) (neighborhood h S) 0 x -
    (read (period h) x - value h t)) ((continuous_const.mul a).sub (c.sub continuous_const))
    (narrow p t S)
  have i := a.integrable_of_hasCompactSupport (μ := (μ : Measure State))
    (HasCompactSupport.of_compactSpace _)
  have j := c.integrable_of_hasCompactSupport (μ := (μ : Measure State))
    (HasCompactSupport.of_compactSpace _)
  have k : Integrable (fun x => read (period h) x - value h t) (μ : Measure State) :=
    j.sub (integrable_const _)
  rw [integral_sub (i.const_mul _) k,integral_const_mul,PeriodicDefects.expectation,
    integral_sub j (integrable_const _),LocalSignal.mean (period_pos p) law.2,
    integral_const,probReal_univ,one_smul] at v
  exact v.trans (mul_le_mul_of_nonneg_left (density p cost temp law b) (by norm_num))

theorem half (p : 0 < h) (cost : Price h t J S κ) (temp : 0 < β)
    (law : At β K μ) (b : response μ = middle h t) :
    |chance μ (orbit h t) (neighborhood h S) 0 - 1/2| ≤ 4 * exp (1-β*κ) / separation h := by
  have e : response μ - value h t = separation h / 2 := by
    have g : value (h+1) t - value h t = separation h := gap p t
    rw [b,middle]
    linarith only [g]
  have v := proportion p cost temp law (center p b)
  rw [e,← mul_one_div (separation h) 2,← mul_sub,abs_mul,abs_of_pos (TwoSignals.positive p),
    mul_comm] at v
  exact (le_div_iff₀ (TwoSignals.positive p)).mpr v

end Thermal.LayerOrder
