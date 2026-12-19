module

public import Lattice.CropRemainder
public import Lattice.CrossVarianceNegative

/-!
# Uniform finite-set bounds for both entropy remainders
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical Lattice.Symbol
open Lattice.Symbol Lattice.Crystal
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
namespace Lattice.CropRemainder

theorem rule_card_bound {G : Type*} [AddCommGroup G] [DecidableEq G] [Countable G]
    {f : Finset G → ℝ} (r : LocalRule.Rule f) (h : f ∅ = 0) (A : Finset G) :
    |f A| ≤ r.K*(A.card:ℝ) := by
  have hB := SiteChange.extend (F := A) (w := fun _ => r.K)
    (q := f) (fun _ _ _ _ hx => r.bounded hx) (C := ∅) (Finset.empty_subset _) (Finset.Subset.rfl)
  simpa [h,nsmul_eq_mul,mul_comm] using hB

variable {d : Type*} [Fintype d] {a e : UnitAddTorus d → ℝ} {α : ℝ}

theorem variance_card_bound (ha : Occupation a) (A : Finset (d → ℤ)) :
    |Surface.excess a A| ≤ (A.card:ℝ) := by
  rw [Surface.excess,Symbol.variance ha]
  let w := Sampling.weight (coeff a)
  have wn (h : d → ℤ) : 0 ≤ w h := Complex.normSq_nonneg _
  have ws : Summable w := (parseval ha).summable
  have h (i : d → ℤ) : w i*(crossings A i:ℝ) ≤ w i*(A.card:ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (wn i)
    exact_mod_cast Finset.card_filter_le A _
  have s : Summable (fun i => w i*(crossings A i:ℝ)) :=
    (ws.mul_right _).of_nonneg_of_le (fun i => mul_nonneg (wn i) (Nat.cast_nonneg _)) h
  rw [abs_of_nonneg (tsum_nonneg (fun i => mul_nonneg (wn i) (Nat.cast_nonneg _)))]
  refine (s.tsum_le_tsum h (ws.mul_right _)).trans ?_
  rw [tsum_mul_right]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (CrossVariance.total_weight_le ha)

theorem entropy_card_bound (ha : Occupation a) (hα : 0 < α) (A : Finset (d → ℤ)) :
    |SiteTrace.excess ha (entropy α) A| ≤ (2*Real.log 2)*(A.card:ℝ) := by
  have h := rule_card_bound (TraceLimit.entropy_excess_rule ha hα) (SiteTrace.excess_empty ha _) A
  rwa [TraceLimit.entropy_excess_rule_cap] at h

theorem entropyM_card_bound (ha : Occupation a) (hα : 0 < α) (A : Finset (d → ℤ)) :
    |OuterTrace.entropyM ha hα A| ≤ (2*Real.log 2)*(A.card:ℝ) := by
  have h := rule_card_bound (OuterTrace.entropyM_rule ha hα) (OuterTrace.entropyM_empty ha hα) A
  rwa [OuterTrace.entropyM_rule_cap] at h

def uniformConstant (α : ℝ) : ℝ := 2*Real.log 2 + |weight α|

theorem uniformConstant_nonneg (α : ℝ) : 0 ≤ uniformConstant α := by
  unfold uniformConstant
  exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (abs_nonneg _)

theorem uniform_abs_bound (me : Measurable e) (μ : ℝ) (hα : 0 < α) (T : ℝ)
    (A : Finset (d → ℤ)) :
    |q me μ α T A| ≤ uniformConstant α * (A.card:ℝ) ∧
    |m me μ hα T A| ≤ uniformConstant α * (A.card:ℝ) := by
  let a := Cooling.occupation e μ T
  let ha := Cooling.valid me μ T
  have hv : |weight α * Surface.excess a A| ≤ |weight α| * (A.card:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (variance_card_bound ha A) (abs_nonneg _)
  constructor
  · exact (abs_sub _ _).trans ((add_le_add (entropy_card_bound ha hα A) hv).trans_eq (by
      unfold uniformConstant; ring))
  · exact (abs_sub _ _).trans ((add_le_add (entropyM_card_bound ha hα A) hv).trans_eq (by
      unfold uniformConstant; ring))

end Lattice.CropRemainder
