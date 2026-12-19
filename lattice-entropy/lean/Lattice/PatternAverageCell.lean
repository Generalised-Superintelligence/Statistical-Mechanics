module

public import Lattice.ShiftTraceMean

/-!
# Periodization over the unit cell

The integral of an integrable real function is its exact shift-averaged
lattice sum. Absolute integrability justifies exchanging the sum and
integral, including for signed statistics.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise
open Lattice.Crystal
namespace Lattice.PatternAverage

variable {d : Type*} [Fintype d]

local instance latticeAddAction : AddAction (d → ℤ) (d → ℝ) :=
  AddAction.compHom _ latticeCast

local instance latticeMeasurableTranslation :
    MeasurableConstVAdd (d → ℤ) (d → ℝ) where
  measurable_const_vadd _n := measurable_const.add measurable_id

local instance latticeTranslationInvariant :
    VAddInvariantMeasure (d → ℤ) (d → ℝ) (volume : Measure (d → ℝ)) where
  measure_preimage_vadd n _S hS :=
    (measurePreserving_add_left volume (latticeCast n)).measure_preimage hS.nullMeasurableSet

private theorem cell_domain :
    IsAddFundamentalDomain (d → ℤ) (unitCell : Set (d → ℝ)) := by
  apply IsAddFundamentalDomain.mk'
  · exact (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet
  · intro x
    refine ⟨fun i => -⌊x i⌋, ?_, ?_⟩
    · intro i _
      change ((↑(-⌊x i⌋) : ℝ) + x i) ∈ Set.Ico 0 1
      rw [Int.cast_neg, neg_add_eq_sub]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact Int.lt_floor_add_one _)⟩
    · intro m hm
      funext i
      have hv := hm i (Set.mem_univ i)
      change ((↑(m i) : ℝ) + x i) ∈ Set.Ico 0 1 at hv
      have hf := Int.floor_eq_zero_iff.mpr hv
      rw [add_comm, Int.floor_add_intCast] at hf
      exact eq_neg_of_add_eq_zero_right hf

theorem periodization (f : (d → ℝ) → ℝ) (hf : Integrable f) :
    (∫ θ in unitCell, ∑' n : d → ℤ, f (latticeCast n+θ)) = ∫ x, f x := by
  let F (n : d → ℤ) (θ : d → ℝ) := f (latticeCast n+θ)
  have hi (n : d → ℤ) : IntegrableOn (F n) unitCell :=
    ((measurePreserving_add_left volume (latticeCast n)).integrable_comp_of_integrable hf).integrableOn
  have hdom := cell_domain (d:=d)
  have e := hdom.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)
  change (∫⁻ x, ‖f x‖ₑ) = ∑' n : d → ℤ, ∫⁻ θ in unitCell, ‖F n θ‖ₑ at e
  have hfin : (∑' n : d → ℤ, ∫⁻ θ in unitCell, ‖F n θ‖ₑ) ≠ ⊤ := by
    rw [← e]
    exact hf.hasFiniteIntegral.ne
  have hs : Summable (fun n : d → ℤ => ∫ θ in unitCell, ‖F n θ‖) := by
    convert ENNReal.summable_toReal hfin using 1
    funext n
    exact integral_norm_eq_lintegral_eNorm (hi n).aestronglyMeasurable
  have g := hdom.integral_eq_tsum'' f hf
  change (∫ x, f x) = ∑' n : d → ℤ, ∫ θ in unitCell, F n θ at g
  exact (integral_tsum_of_summable_integral_norm hi hs).symm.trans g.symm

#print axioms periodization

end Lattice.PatternAverage
