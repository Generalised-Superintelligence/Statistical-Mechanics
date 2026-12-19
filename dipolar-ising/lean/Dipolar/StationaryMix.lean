module

public import Dipolar.MeanSquare

/-!
# Mixtures of stationary spin laws

The infinite-volume energy inherits affinity from the open sample
energies, with both the interaction and the field retained.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Dipolar.Stationary Dipolar.PlaneEnergy Dipolar.OpenHamiltonian

namespace Dipolar.StationaryMix

def mix (t : ℝ) (μ ν : Measure Config) :=
  ENNReal.ofReal t • μ + ENNReal.ofReal (1-t) • ν

variable {μ ν : Measure Config} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {t : ℝ}

theorem probability (a : 0 ≤ t) (b : t ≤ 1) (μ ν : Measure Config)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (mix t μ ν) := by
  constructor
  simp only [mix,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one,
    ← ENNReal.ofReal_add a (sub_nonneg.mpr b),add_sub_cancel,ENNReal.ofReal_one]

theorem finite (t : ℝ) (μ : Measure Config) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal t • μ) := by
  constructor
  simp [smul_apply,ENNReal.ofReal_lt_top]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem invariant (t : ℝ) (i : Invariant μ) (j : Invariant ν) : Invariant (mix t μ ν) := by
  intro x
  refine ⟨(shift x).measurable,?_⟩
  rw [mix,Measure.map_add _ _ (shift x).measurable,
    ((i x).smul_measure _).map_eq,((j x).smul_measure _).map_eq]

theorem integral (a : 0 ≤ t) (b : t ≤ 1) (μ ν : Measure Config)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Config → ℝ} (c : Continuous f) :
    (∫ x, f x ∂mix t μ ν) = t*(∫ x, f x ∂μ) + (1-t)*(∫ x, f x ∂ν) := by
  let _ := finite t μ
  let _ := finite (1-t) ν
  rw [mix,integral_add_measure (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal a,
    ENNReal.toReal_ofReal (sub_nonneg.mpr b),smul_eq_mul,smul_eq_mul]

theorem energy_value (a : 0 ≤ t) (b : t ≤ 1) (i : Invariant μ) (j : Invariant ν) (J B : ℝ) :
    energy (mix t μ ν) J B = t * energy μ J B + (1-t) * energy ν J B := by
  let _ := probability a b μ ν
  have l := ((MeanSquare.converges i J B).const_mul t).add
    ((MeanSquare.converges j J B).const_mul (1-t))
  refine tendsto_nhds_unique (MeanSquare.converges (invariant t i j) J B) ?_
  exact l.congr (fun n =>
    (integral a b μ ν (MeanSquare.continuous_density n J B)).symm)

theorem frequency (a : 0 ≤ t) (b : t ≤ 1) (μ ν : Measure Config)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set Config) :
    (mix t μ ν).real A = t * μ.real A + (1-t) * ν.real A := by
  let _ := finite t μ
  let _ := finite (1-t) ν
  rw [mix,measureReal_def,add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal a,
    ENNReal.toReal_ofReal (sub_nonneg.mpr b),measureReal_def]

end Dipolar.StationaryMix
