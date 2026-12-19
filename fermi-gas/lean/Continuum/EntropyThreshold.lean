module

public import Continuum.VarianceDensity

/-!
# Interpolating between variance and an eigenvalue moment
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (test price)
open Continuum.RankBound (Cost)
open Continuum.CutTrace (Represents)
open Continuum.MixedReduction (Functional)
open Continuum.VarianceResolvent (variance)
open Continuum.EntropyBudget (Controlled)
open Continuum.Band (Window Dom kernel)
open Continuum.OrthogonalJoin (embed)
open scoped NNReal Pointwise ENNReal
open Continuum.Band (data)
open Continuum.UnitShell (tile)
open Continuum.ScaledMixed (scale)
open Continuum.CountKernel (unitMass)
open Continuum.TraceExcess (value excess weight)
open Continuum.PowerEnvelope (moment)
open Continuum.Band (finite)
open Continuum.Cosine (deficit)
open Continuum.SpectralBody (angular)
open Continuum.DampedPair (pair)
open Continuum.Renyi (entropy)
namespace Continuum.EntropyThreshold

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

theorem endpoint (p : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (0:ℝ) 1,
      entropy α x ≤ ε * x^q + K * variance x := by
  obtain ⟨s,C,h,c,b⟩ := Renyi.admissible p
  let q := min (s/2) (1/2)
  have a : 0 < q := lt_min (by linarith) (by norm_num)
  have g : q < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨q,⟨a,lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,?_⟩
  intro ε j
  have l : Continuous (fun t : ℝ => C * t^(s-q)) :=
    continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr g.le))
  obtain ⟨δ,k,z⟩ := Metric.continuousAt_iff.mp (l.continuousAt (x := 0)) ε j
  refine ⟨C/δ^2,by positivity,?_⟩
  intro x hx
  have u := hx.1
  have v := sub_nonneg.mpr hx.2
  let t := min x (1-x)
  have w : 0 ≤ t := le_min u v
  have tx : t ≤ x := min_le_left _ _
  have ty : t ≤ 1-x := min_le_right _ _
  have f : entropy α x ≤ C * t^s := by
    rcases min_choice x (1-x) with e|e
    · change t = x at e
      rw [e]
      exact (b x hx).2
    change t = 1-x at e
    rw [e,← Renyi.reflect α x]
    exact (b _ ⟨v,by linarith⟩).2
  unfold variance
  by_cases m : t < δ
  · have r := z (x := t) (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg w])
    rw [Real.dist_eq,Real.zero_rpow (sub_pos.mpr g).ne',mul_zero,sub_zero] at r
    apply f.trans
    conv_lhs => rw [show s = s-q+q by ring,Real.rpow_add_of_nonneg w (by linarith) a.le,← mul_assoc]
    exact (mul_le_mul (le_trans (le_abs_self _) r.le)
      (Real.rpow_le_rpow w tx a.le) (by positivity) j.le).trans
        (le_add_of_nonneg_right (by positivity))
  have y := le_of_not_gt m
  have i := Real.rpow_le_one w (tx.trans hx.2) h.le
  refine f.trans ((mul_le_of_le_one_right c i).trans ?_)
  apply le_add_of_nonneg_of_le (by positivity)
  calc
    C = C / δ^2 * δ^2 := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul (y.trans tx) (y.trans ty) k.le u) (by positivity)

theorem bound (p : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ D Γ : Window E,
      0 ≤ Band.trace D Γ (entropy α) ∧
      Band.trace D Γ (entropy α) ≤ ε * moment D Γ q + K * Band.trace D Γ variance := by
  obtain ⟨s,h,u⟩ := endpoint p
  refine ⟨s,h,?_⟩
  intro ε e
  obtain ⟨K,k,w⟩ := u ε e
  refine ⟨K,k,?_⟩
  intro D Γ
  let z := data D Γ
  obtain ⟨a,b⟩ := RenyiTrace.bounds z (Renyi.admissible p)
  have c := (CutTrace.fluctuation.{u}).sum z.level z.interval z.powers
  have t := ((z.powers s h.1).mul_left ε).add (c.mul_left K)
  refine ⟨tsum_nonneg a,?_⟩
  have i := b.tsum_le_tsum (fun j => w _ (z.interval j)) t
  rw [Summable.tsum_add ((z.powers s h.1).mul_left ε) (c.mul_left K),
    tsum_mul_left,tsum_mul_left] at i
  exact i

end Continuum.EntropyThreshold
