module

public import Thermal.BulkDensity

/-!
# Exponentially few bad windows

For a common-period family with a Peierls cost κ, tuning the reserved
part of the cost to 1/β yields an error at most exp(1-βκ) at the
reference exchange. Perturbing the exchange adds at most four times
the shift in the dimensionless coupling. The window may be any
finite set. No estimate on the connectivity of its defects enters.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Thermal.Specification Thermal.SquareSignal Thermal.Pure
open Thermal.Patterns Thermal.Periodic Thermal.WindowTest Thermal.DefectBound
open Thermal.CodedPressure

namespace Thermal.PeriodicDefects

def Invariant (μ : Law Plane) :=
  ∀ i : Plane, MeasurePreserving (fun x => move x i) (μ : Measure State) (μ : Measure State)

def bad (P : State → Prop) (S : Finset Plane) (i : Plane) :=
  {x : State | i ∈ defects P S x}

def chance (μ : Law Plane) (P : State → Prop) (S : Finset Plane) (i : Plane) :=
  (μ : Measure State).real (bad P S i)

variable {P : State → Prop} {S : Finset Plane} {μ : Law Plane} {q : State}
variable {J K β κ u : ℝ} {n : ℕ}

theorem measurable (P : State → Prop) (S : Finset Plane) (i : Plane) :
    MeasurableSet (bad P S i) := by
  have e : bad P S i = failed P S i ⁻¹' {1} := by
    ext x
    simp [bad,failed]
  rw [e]
  exact (measurableSet_singleton _).preimage (WindowTest.continuous _ _ _).measurable

theorem expectation (μ : Law Plane) (P : State → Prop) (S : Finset Plane) (i : Plane) :
    (∫ x, failed P S i x ∂(μ : Measure State)) = chance μ P S i := by
  have e : failed P S i = (bad P S i).indicator (1 : State → ℝ) := by
    funext x
    by_cases h : i ∈ defects P S x <;> simp [failed,Set.indicator,bad,h]
  rw [e,integral_indicator_one (measurable P S i)]
  rfl

theorem uniform (inv : Invariant μ) (P : State → Prop) (S : Finset Plane) (i : Plane) :
    chance μ P S i = chance μ P S 0 := by
  have e : bad P S i = (fun x => move x i) ⁻¹' bad P S 0 := by
    ext x
    simp only [bad,Set.mem_preimage,Set.mem_ofPred_eq,defects,move,add_zero]
  unfold chance Measure.real
  rw [e,(inv i).measure_preimage (measurable P S 0).nullMeasurableSet]

theorem estimate (temp : 0 < β) (p : 0 < n) (hq : P q)
    (periodic : ∀ r, P r → Repeats n r) (cost : Pays J P (enlarge n S) κ)
    (lo : 0 ≤ u) (hi : u ≤ κ) (law : IsGibbs (dipolar K) β μ)
    (inv : Invariant μ) (i : Plane) :
    u * chance μ P S i ≤ 4 * |K-J| + rate β (κ-u) := by
  apply BulkDensity.density temp p hq periodic cost lo hi law
  intro j
  rw [expectation,uniform inv P S j,uniform inv P S i]

theorem sharp_rate (temp : 0 < β) (p : 0 < n) (hq : P q)
    (periodic : ∀ r, P r → Repeats n r) (cost : Pays J P (enlarge n S) κ)
    (law : IsGibbs (dipolar K) β μ) (inv : Invariant μ) (i : Plane) :
    chance μ P S i ≤ 4 * β * |K-J| + Real.exp (1-β*κ) := by
  rcases le_total (1/β) κ with hi|hi
  · have a := estimate temp p hq periodic cost (by positivity : 0 ≤ 1/β) hi law inv i
    have b := exponential temp (κ-1/β)
    have e : -(β*(κ-1/β)) = 1-β*κ := by field_simp; ring
    rw [e] at b
    have f := a.trans (add_le_add le_rfl b)
    field_simp at f
    linarith only [f]
  · have a : β*κ ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ temp).mp hi
    have b : (1:ℝ) ≤ Real.exp (1-β*κ) := Real.one_le_exp (sub_nonneg.mpr a)
    have c : chance μ P S i ≤ 1 := by
      unfold chance
      exact measureReal_le_one
    exact (c.trans b).trans (le_add_of_nonneg_left (by positivity))

theorem stable (p : 0 < n) (hq : P q) (periodic : ∀ r, P r → Repeats n r)
    (cost : Stability J P) (S : Finset Plane) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, 0 < β → ∀ K : ℝ, ∀ μ : Law Plane,
      IsGibbs (dipolar K) β μ → Invariant μ → ∀ i : Plane,
      chance μ P S i ≤ 4 * β * |K-J| + Real.exp (1-β*κ) := by
  obtain ⟨κ,a,b⟩ := cost (enlarge n S)
  exact ⟨κ,a,fun _ temp _ _ law inv i => sharp_rate temp p hq periodic b law inv i⟩

end Thermal.PeriodicDefects
