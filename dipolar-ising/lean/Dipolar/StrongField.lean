module

public import Dipolar.IntegratedHeat
public import Dipolar.QuarterIntegral
public import Dipolar.CheckerTheorem

/-!
# A uniform field interval through the accumulation exchange

Separate the plaquette cost into its compulsory part 2|m| and its
excess. Each part pays for a different term of the energy. In
particular one need not use the weakest Fourier coefficient for both.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter Topology
open Dipolar.Stationary Dipolar.PlaneEnergy Dipolar.SpectralGap Dipolar.FilterAverage
open Dipolar.IntegratedHeat Dipolar.MixedSymbol Dipolar.LineGain Dipolar.CheckerBound
open Dipolar.CheckerLaw Dipolar.CheckerTheorem Dipolar.BoundaryError
open Dipolar.PlaneKernel (Site)
open Dipolar.OpenHamiltonian

namespace Dipolar.StrongField

variable {μ : Measure Config} [IsProbabilityMeasure μ] {J B : ℝ} {h : ℕ}

theorem integrated (inv : Invariant μ) :
    (25/256) * slack μ + symbol (π/2) (π/2) * bias μ ≤ 2 * residual (pair μ) := by
  obtain ⟨ν,p⟩ := SpectralLaw.exists_law (correlation inv)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right reserved_floor
    (slack_nn inv)) (le_refl (symbol (π/2) (π/2) * bias μ))) ?_
  rw [representation,← integral_mul_const,← integral_mul_const,← energy_identity inv p,
    ← integral_add (reserved_int.mul_const _) ((MixedSymbol.integrable _ _).mul_const _)]
  refine integral_mono_ae ((reserved_int.mul_const _).add
    ((MixedSymbol.integrable _ _).mul_const _)) (IntegratedHeat.integrable _) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  rw [factorization hs,← sq]
  exact split_bound inv p hs

theorem residual_bound (inv : Invariant μ) :
    (25/512) * slack μ + (327/1000) * bias μ ≤ residual (pair μ) := by
  linarith only [integrated inv,mul_le_mul_of_nonneg_right QuarterIntegral.quarter.le (bias_nn μ)]

def allowance (J B : ℝ) (h : ℕ) :=
  min (25/512 - gain J h) (327/1000 - gain J h - |B|/2)

theorem coercive (inv : Invariant μ) (J B : ℝ) (h : ℕ) :
    reference J h + defect μ J false + defect μ J true + (∫ x, price J h x ∂μ) +
      allowance J B h * cost (pair μ) ≤ energy μ J B := by
  have s : allowance J B h ≤ 25/512 - gain J h := min_le_left _ _
  have b : allowance J B h ≤ 327/1000 - gain J h - |B|/2 := min_le_right _ _
  have a := le_abs_self (B * magnetization μ)
  rw [abs_mul] at a
  have u := add_le_add (mul_le_mul_of_nonneg_right s (slack_nn inv))
    (mul_le_mul_of_nonneg_right b (bias_nn μ))
  have r := residual_bound inv
  rw [physical inv,price_mean inv]
  unfold reference defect gain
  unfold slack bias at r
  unfold slack bias gain at u
  linarith only [a,r,u]

theorem lower (inv : Invariant μ) (w : choice J h) (B : ℝ) :
    reference J h + allowance J B h * cost (pair μ) ≤ energy μ J B := by
  have n : 0 ≤ ∫ x, price J h x ∂μ := integral_nonneg (price_nonneg w)
  linarith only [coercive inv J B h,(line_defect inv J false).1,(line_defect inv J true).1,n]

theorem uniform (low : J ≤ Moments.threshold) (field : |B| ≤ 3/5) (h : ℕ) :
    1/3000 < allowance J B h := by
  rw [allowance,lt_min_iff]
  constructor <;> linarith only [field,gain_bound low h,StaggerBound.sharp_excess]

theorem classification (inv : Invariant μ) (w : choice J h) (pos : 0 < allowance J B h) :
    reference J h ≤ energy μ J B ∧
    (energy μ J B = reference J h ↔ ∀ᵐ x ∂μ, optimal J h x) := by
  have q := lower inv w B
  have p := Corners.field inv
  have nn : 0 ≤ cost (pair μ) := (mul_nonneg (by norm_num) (abs_nonneg _)).trans p
  refine ⟨(le_add_of_nonneg_right (mul_nonneg pos.le nn)).trans q,?_,fun u => sufficient inv w u B⟩
  intro eq
  have z : cost (pair μ) = 0 :=
    le_antisymm (le_of_mul_le_mul_left (by linarith only [q,eq]) pos) nn
  have n : magnetization μ = 0 := abs_eq_zero.mp (le_antisymm
    (by linarith only [p,z]) (abs_nonneg _))
  have small : 0 < margin J 0 h := by
    rw [margin,abs_zero,zero_div,sub_zero]
    exact lt_of_lt_of_le pos (min_le_left _ _)
  apply necessary inv w small
  simpa only [energy,n,mul_zero,sub_zero] using eq

theorem stationary_lower (w : choice J h) (pos : 0 < allowance J B h) :
    LowerBound J B (reference J h) :=
  fun _ _ inv => (classification inv w pos).1

theorem convergence_of_pattern (w : choice J h) (pos : 0 < allowance J B h)
    {x : Config} (u : optimal J h x) (a : ℕ → Site) :
    Tendsto (fun n => density n (shift (a n) x) J B) atTop (𝓝 (reference J h)) := by
  obtain ⟨μ,hμ,inv,e,q⟩ := atom w u B
  exact AtomicMinimum.convergence inv (stationary_lower w pos) e q a

theorem near_minimum (w : choice J h) (pos : 0 < allowance J B h)
    (X : ℕ → Config) (lim : Tendsto (fun n => density n (X n) J B) atTop (𝓝 (reference J h))) :
    Tendsto (fun n => SpectralGap.cost (pair (TiledSquare.law n (X n)))) atTop (𝓝 0) := by
  have r : Tendsto (fun n => (density n (X n) J B + error J n - reference J h) / allowance J B h)
      atTop (𝓝 0) := by
    simpa only [add_zero,sub_self,zero_div] using
      ((lim.add (tends_to_zero J)).sub_const (reference J h)).div_const (allowance J B h)
  refine squeeze_zero (fun n => ?_) (fun n => ?_) r
  · exact (mul_nonneg (by norm_num) (abs_nonneg _)).trans
      (Corners.field (TiledSquare.invariant n (X n)))
  · rw [le_div_iff₀ pos]
    linarith only [lower (TiledSquare.invariant n (X n)) w B,
      (abs_sub_le_iff.mp (BoundaryError.uniform J B n (X n))).1]

/-- A sharp bound for all configurations and a classification for all
stationary laws, at a specified minimizing width. Width zero denotes
the limiting stripe. -/
theorem sharp (w : choice J h) (pos : 0 < allowance J B h) :
    (∀ X : ℕ → Config, reference J h ≤ liminf (fun n => density n (X n) J B) atTop) ∧
    (∃ x, optimal J h x) ∧
    (∀ x, optimal J h x → ∀ a : ℕ → Site,
      Tendsto (fun n => density n (shift (a n) x) J B) atTop (𝓝 (reference J h))) ∧
    (∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
      reference J h ≤ energy μ J B ∧
      (energy μ J B = reference J h ↔ ∀ᵐ x ∂μ, optimal J h x)) :=
  ⟨arbitrary (stationary_lower w pos),exists_pattern w,
    fun _ u => convergence_of_pattern w pos u,fun _ _ inv => classification inv w pos⟩

theorem checkerboards (low : J ≤ Moments.threshold) (field : |B| ≤ 3/5) :
    ∃ h : ℕ, choice J h ∧
      (∀ X : ℕ → Config, reference J h ≤ liminf (fun n => density n (X n) J B) atTop) ∧
      (∃ x, optimal J h x) ∧
      (∀ x, optimal J h x → ∀ a : ℕ → Site,
        Tendsto (fun n => density n (shift (a n) x) J B) atTop (𝓝 (reference J h))) ∧
      (∀ μ : Measure Config, IsProbabilityMeasure μ → Invariant μ →
        reference J h ≤ energy μ J B ∧
        (energy μ J B = reference J h ↔ ∀ᵐ x ∂μ, optimal J h x)) := by
  obtain ⟨h,w⟩ := exists_choice J
  exact ⟨h,w,sharp w (lt_trans (by norm_num) (uniform low field h))⟩

end Dipolar.StrongField
