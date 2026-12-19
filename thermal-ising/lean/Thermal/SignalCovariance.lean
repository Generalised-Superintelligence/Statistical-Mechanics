module

public import Thermal.SignalField

/-!
# A lower bound on the range of exchange correlations

Control the zero-displacement second moment and telescope the change
in the two-point function along a nearest-neighbor path. Every step
costs at most a constant times the probability of a failed local test.
The bound is for a period average of bond products.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Thermal.Specification Thermal.SquareSignal Thermal.Pure
open Thermal.Patterns Thermal.PeriodicDefects Thermal.WindowTest Thermal.TwoSignals
open Thermal.TiltedDensity Thermal.StationaryResponse Thermal.ResponseLayer
open Thermal.SignalField Thermal.Mixing

namespace Thermal.SignalCovariance

def moment (μ : Law Plane) (h : ℕ) (t : Bool) (i : Plane) :=
  means μ (sample h t 0 * sample h t i)

def distance (i : Plane) := (i 0).natAbs + (i 1).natAbs

variable {h : ℕ} {t : Bool} {μ : Law Plane} {i a : Plane} {J K β κ : ℝ}

theorem origin (p : 0 < h) (t : Bool) (μ : Law Plane) :
    |moment μ h t 0 - level h| ≤ 16 * chance μ (both h t) (window h) 0 := by
  have key (x : State) :
      |sample h t 0 x * sample h t 0 x - level h| ≤
        16 * failed (both h t) (window h) 0 x := by
    rw [← sq]
    by_cases e : (0:Plane) ∈ defects (both h t) (window h) x
    · have z : 0 ≤ level h := sq_nonneg _
      have b : sample h t 0 x ^ 2 ≤ 16 := by
        have r := pow_le_pow_left₀ (abs_nonneg _) (SignalField.bound p t 0 x) 2
        rwa [sq_abs,show (4:ℝ)^2 = 16 by norm_num] at r
      rw [show failed _ _ 0 x = 1 from (ite_eq_left e : failed (both h t) _ _ x = _),
        mul_one,abs_le]
      constructor <;> linarith only [sq_nonneg (sample h t 0 x),b,z,level_bound p]
    · simp [failed,e,square p e]
  have r := LayerOrder.rare μ (f := fun x => sample h t 0 x * sample h t 0 x - level h)
    (((sample h t 0).continuous.mul (sample h t 0).continuous).sub continuous_const) key
  have k : Integrable (fun x => sample h t 0 x * sample h t 0 x) (μ : Measure State) :=
    integrable_test μ (sample h t 0 * sample h t 0)
  rw [integral_sub k (integrable_const _),integral_const,probReal_univ,one_smul] at r
  exact r

theorem step (p : 0 < h) (t : Bool) (inv : Invariant μ) (i : Plane) (e : a ∈ steps) :
    |moment μ h t (i+a) - moment μ h t i| ≤
      32 * chance μ (both h t) (window h) 0 := by
  let f (j : Plane) := sample h t 0 * sample h t j
  have key (x : State) : |f (i+a) x - f i x| ≤ 32 * failed (both h t) (window h) i x := by
    change |sample h t 0 x * sample h t (i+a) x - sample h t 0 x * sample h t i x| ≤ _
    rw [← mul_sub,abs_mul]
    by_cases v : i ∈ defects (both h t) (window h) x
    · have d := (abs_sub (sample h t (i+a) x) (sample h t i x)).trans
        (add_le_add (SignalField.bound p t _ x) (SignalField.bound p t _ x))
      rw [show failed _ _ i x = 1 from (ite_eq_left v : failed (both h t) _ _ x = _)]
      exact (mul_le_mul (SignalField.bound p t _ x) d (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    · simp [failed,v,neighbor p v e]
  have u := (f (i+a)).continuous.sub (f i).continuous
  have v := ((WindowTest.continuous (both h t) (window h) i).integrable_of_hasCompactSupport
    (μ := (μ : Measure State)) (HasCompactSupport.of_compactSpace _)).const_mul 32
  have r := integral_mono (u.abs.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) v key
  rw [integral_const_mul,PeriodicDefects.expectation,uniform inv _ _ i] at r
  unfold moment means
  rw [← integral_sub (integrable_test μ _) (integrable_test μ _)]
  exact (abs_integral_le_integral_abs ..).trans r

theorem closer (i : Plane) (z : i ≠ 0) :
    ∃ j a, a ∈ steps ∧ i = j+a ∧ distance i = distance j + 1 := by
  have b : i 0 ≠ 0 ∨ i 1 ≠ 0 := by
    by_contra! h
    exact z (by funext j; fin_cases j; exact h.1; exact h.2)
  suffices ∃ a ∈ steps, distance i = distance (i-a) + 1 by
    obtain ⟨a,e,w⟩ := this
    exact ⟨i-a,a,e,(sub_add_cancel ..).symm,w⟩
  rcases b with b|b
  · rcases lt_or_gt_of_ne b with v|v
    · refine ⟨-east,by simp [steps],?_⟩
      simp [distance,east]; omega
    · refine ⟨east,by simp [steps],?_⟩
      simp [distance,east]; omega
  · rcases lt_or_gt_of_ne b with v|v
    · refine ⟨-north,by simp [steps],?_⟩
      simp [distance,north]; omega
    · refine ⟨north,by simp [steps],?_⟩
      simp [distance,north]; omega

theorem telescope (p : 0 < h) (t : Bool) (inv : Invariant μ) (i : Plane) :
    |moment μ h t i - level h| ≤
      (16 + 32 * distance i) * chance μ (both h t) (window h) 0 := by
  by_cases e : i = 0
  · subst i; simpa [distance] using origin p t μ
  obtain ⟨j,a,s,rfl,v⟩ := closer i e
  have w := telescope p t inv j
  refine (abs_sub_le _ (moment μ h t j) _).trans
    ((add_le_add (step p t inv j s) w).trans ?_)
  rw [v,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)
termination_by distance i
decreasing_by omega

theorem centered (p : 0 < h) (cost : Price h t J (stencil h) κ)
    (temp : 0 < β) (law : At β K μ) (b : response μ = middle h t) (i : Plane) :
    |cov μ (sample h t 0) (sample h t i) - level h| ≤
      (16 + 32 * distance i) * Real.exp (1-β*κ) := by
  rw [cov,SignalField.mean p law.2,b,sub_self,zero_mul,sub_zero]
  exact (telescope p t law.2 i).trans (mul_le_mul_of_nonneg_left
    (LayerOrder.density p cost temp law (LayerOrder.center p b)) (by positivity))

end Thermal.SignalCovariance
