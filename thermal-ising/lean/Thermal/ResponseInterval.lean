module

public import Thermal.StationaryResponse

/-!
# Intermediate values for stationary Gibbs responses

Closedness in exchange lets us bracket an arbitrary target with two laws
at the *same* exchange. Their convex combination is again a stationary
Gibbs law. This also covers continuous response, when the bracketing laws
can coincide.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Thermal.Specification Thermal.SquareSignal Thermal.Pure
open Thermal.TiltedDensity Thermal.StationaryResponse

namespace Thermal.ResponseInterval

variable {a β J K : ℝ} {μ ν : Law Plane}

def combination (a : ℝ) (μ ν : Law Plane) :=
  ENNReal.ofReal a • (μ : Measure State) + ENNReal.ofReal (1-a) • (ν : Measure State)

def mix (lo : 0 ≤ a) (hi : a ≤ 1) (μ ν : Law Plane) : Law Plane :=
  ⟨combination a μ ν,by
    constructor
    simp only [combination,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one,
      ← ENNReal.ofReal_add lo (sub_nonneg.mpr hi),add_sub_cancel,ENNReal.ofReal_one]⟩

private theorem finite (a : ℝ) (μ : Law Plane) :
    IsFiniteMeasure (ENNReal.ofReal a • (μ : Measure State)) := by
  constructor
  simp [smul_apply,ENNReal.ofReal_lt_top]

theorem mean (lo : 0 ≤ a) (hi : a ≤ 1) (μ ν : Law Plane) {f : State → ℝ} (c : Continuous f) :
    (∫ x, f x ∂(mix lo hi μ ν : Measure State)) =
     a * (∫ x, f x ∂(μ : Measure State)) + (1-a) * (∫ x, f x ∂(ν : Measure State)) := by
  let _ := finite a μ
  let _ := finite (1-a) ν
  change (∫ x, f x ∂combination a μ ν) = _
  rw [combination,integral_add_measure
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal lo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hi),smul_eq_mul,smul_eq_mul]

theorem convex (lo : 0 ≤ a) (hi : a ≤ 1) (l : At β J μ) (r : At β J ν) :
    At β J (mix lo hi μ ν) := by
  constructor
  · intro A f c
    rw [mean lo hi _ _ c,mean lo hi _ _ (continuous_resample (dipolar J) β A c),
      l.1 A f c,r.1 A f c]
  · intro i
    refine ⟨(l.2 i).measurable,?_⟩
    change Measure.map (fun x => Patterns.move x i) (combination a μ ν) = _
    rw [combination,Measure.map_add _ _ (l.2 i).measurable,
      ((l.2 i).smul_measure _).map_eq,((r.2 i).smul_measure _).map_eq]
    rfl

theorem fill {v : ℝ} (l : At β J μ) (r : At β J ν) (p : response μ ≤ v)
    (q : v ≤ response ν) : ∃ γ, At β J γ ∧ response γ = v := by
  rcases p.eq_or_lt with e|e
  · exact ⟨μ,l,e⟩
  let a := (response ν-v)/(response ν-response μ)
  have d := sub_pos.mpr (e.trans_le q)
  have lo : 0 ≤ a := div_nonneg (sub_nonneg.mpr q) d.le
  have hi : a ≤ 1 := (div_le_one d).mpr (sub_le_sub_left p _)
  refine ⟨_,convex lo hi l r,?_⟩
  have t : a * (response ν-response μ) = response ν-v := div_mul_cancel₀ _ d.ne'
  rw [response,mean lo hi μ ν (f := fun x => signal x 0) (TiltedBudget.continuous_signal _)]
  unfold response at t
  linarith only [t]

theorem intermediate {v : ℝ} (o : J ≤ K)
    (a : ∀ μ, At β J μ → response μ ≤ v) (b : ∀ μ, At β K μ → v ≤ response μ) :
    ∃ R ∈ Icc J K, ∃ μ, At β R μ ∧ response μ = v := by
  obtain ⟨R,h,⟨μ,l,p⟩,ν,r,q⟩ := bracket o a b
  exact ⟨R,h,fill l r p q⟩

end Thermal.ResponseInterval
