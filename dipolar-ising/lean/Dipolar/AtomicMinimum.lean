module

public import Dipolar.MeanSquare
public import Dipolar.BoardOrbit

/-!
# Individual minimizing configurations

Every atom of a minimizing stationary law attains its energy in open
squares. The same bound holds at every translate, even if the translate
changes with the size of the square. This avoids a compatibility
condition between the side length and the period.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open Dipolar.PlaneKernel (Site)
open Dipolar.Stationary Dipolar.OpenHamiltonian Dipolar.BoundaryError Dipolar.PlaneEnergy
open Dipolar.Board Dipolar.CheckerMinimum

namespace Dipolar.AtomicMinimum

variable {μ : Measure Config} [IsProbabilityMeasure μ] {J B m : ℝ}

theorem atom_bound (inv : Invariant μ) (low : LowerBound J B m) (optimal : energy μ J B = m)
    (x : Config) (n : ℕ) :
    μ.real {x} * (density n x J B - (m - error J n)) ≤ 2 * error J n := by
  let f := fun y => density n y J B - (m - error J n)
  have i : Integrable (fun y => density n y J B) μ :=
    Corners.integrable (MeanSquare.continuous_density n J B)
  have u : Integrable f μ := i.sub (integrable_const _)
  have p : 0 ≤ᵐ[μ] f := Eventually.of_forall fun y => sub_nonneg.mpr (finite_lower low n y)
  have r : (∫ y in {x}, f y ∂μ) ≤ ∫ y, f y ∂μ := by
    have h := setIntegral_mono_set (t := univ) (s := {x}) u.integrableOn
      (by rwa [Measure.restrict_univ]) (Eventually.of_forall fun _ _ => mem_univ _)
    simpa only [setIntegral_univ] using h
  rw [integral_singleton,smul_eq_mul] at r
  refine r.trans ?_
  unfold f
  rw [integral_sub i (integrable_const _),integral_const,probReal_univ,one_smul]
  linarith only [(abs_sub_le_iff.mp (MeanSquare.bound inv J B n)).1,optimal]

theorem convergence (inv : Invariant μ) (low : LowerBound J B m) (optimal : energy μ J B = m)
    {x : Config} (pos : 0 < μ.real {x}) (a : ℕ → Site) :
    Tendsto (fun n => density n (shift (a n) x) J B) atTop (𝓝 m) := by
  have z := tends_to_zero J
  have left : Tendsto (fun n => m - error J n) atTop (𝓝 m) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := m)).sub z
  have right : Tendsto (fun n => m - error J n + 2 * error J n / μ.real {x}) atTop (𝓝 m) := by
    simpa only [mul_zero,zero_div,add_zero] using left.add ((z.const_mul 2).div_const (μ.real {x}))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le left right (fun n => finite_lower low n _) ?_
  intro n
  have h := atom_bound inv low optimal (shift (a n) x) n
  rw [show μ.real {shift (a n) x} = μ.real {x} by
    rw [measureReal_def,measureReal_def,CheckerMinimum.uniform inv]] at h
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ pos).mpr (by rw [mul_comm]; exact h))

theorem orbit_atom {k : ℕ} (p : 0 < k) (v : Bool) (d : ℤ) (y : Phase k) :
    0 < (orbitLaw p v d).real {sample p v d y} := by
  let _ := probability p v d
  rw [measureReal_def]
  refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
  rw [orbitLaw,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  refine lt_of_lt_of_le ?_ (measure_mono
    (show {y} ⊆ sample p v d ⁻¹' {sample p v d y} from singleton_subset_iff.mpr rfl))
  rw [UniformRun.law,smul_apply,Measure.count_singleton,smul_eq_mul,mul_one]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

end Dipolar.AtomicMinimum
