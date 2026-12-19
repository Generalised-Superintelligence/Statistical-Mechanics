module

public import Dipolar.StripeMinimum

/-!
# Moving a single wall

Change one negative spin in each period of a width-h stripe. In the
two-point function only terms incident to the changed phase can vary.
For a fixed displacement this reduces the sum to two evaluations, one
of which must use the changed color to count a coincidence only once.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset Set Function Dipolar.Stationary
open Dipolar.Board (Phase rotate color)
open Dipolar.UniformRun (first law)
open Dipolar.PlaneKernel (Site)

namespace Dipolar.RunPerturbation

variable {h : ℕ} (p : 0 < h)

def root : Phase h := (first p,false)
def raised (y : Phase h) : Bool := if y = root p then true else y.2
def tint (y : Phase h) : ℝ := if raised p y then 1 else -1
def block (y : Phase h) : Config := fun a => raised p ((rotate p ^ a.1) y)
def tilted := (law h).map (block p)

theorem probability : IsProbabilityMeasure (tilted p) := by
  let _ := UniformRun.probability p
  exact ⟨by rw [tilted,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

theorem translate (a : Site) (y : Phase h) :
    shift a (block p y) = block p ((rotate p ^ a.1) y) := by
  ext b
  rw [shift_apply,block,Prod.fst_add,zpow_add,Equiv.Perm.mul_apply]
  rfl

theorem invariant : Invariant (tilted p) := by
  intro a
  let R := rotate p ^ a.1
  have e : (shift a) ∘ (block p) = block p ∘ R := funext (translate p a)
  refine ⟨(shift a).measurable,?_⟩
  unfold tilted
  rw [Measure.map_map (shift a).measurable (measurable_of_countable _),e,
    ← Measure.map_map (measurable_of_countable _) (CheckerMinimum.permutes R).measurable,
    (CheckerMinimum.permutes R).map_eq]

theorem flat : ∀ᵐ x ∂tilted p, StripeGeometry.flat x := by
  have u : ∀ᵐ x ∂tilted p, ∃ y, block p y = x :=
    (ae_map_iff (measurable_of_countable _).aemeasurable
      (Set.finite_range (block p)).measurableSet).mpr
        (Eventually.of_forall fun y => mem_range_self y)
  filter_upwards [u] with x hx
  obtain ⟨y,rfl⟩ := hx
  exact StripeGeometry.flat_of_profile (v:=false) (fun _ => rfl)

include p in
theorem average (f : Phase h → ℝ) : (∫ y, f y ∂law h) = (2*(h:ℝ))⁻¹ * ∑ y, f y := by
  let _ := UniformRun.probability p
  rw [integral_fintype Integrable.of_finite,mul_sum]
  apply sum_congr rfl
  intro y _
  simp [measureReal_def,law,mul_comm]

theorem change (y : Phase h) : tint p y = color y + if y = root p then 2 else 0 := by
  by_cases a : y = root p
  · subst y
    norm_num [tint,raised,color,root]
  · simp [tint,raised,color,a]

theorem magnetic : magnetization (tilted p) = 1 / h := by
  rw [magnetization,tilted,integral_map (measurable_of_countable _).aemeasurable
    (spin_meas _).aestronglyMeasurable,average p]
  have e (y : Phase h) : spin 0 (block p y) = tint p y := by
    simp [spin,block,tint]
  simp_rw [e,change]
  have q : ∑ y : Phase h, color y = 0 := by
    rw [Fintype.sum_prod_type]
    simp [color]
  rw [sum_add_distrib,q]
  simp

theorem correlation (r : Equiv.Perm (Phase h)) :
    (∑ y, tint p y * tint p (r y)) =
    (∑ y, color y * color (r y)) + 2 * (color (r (root p)) + tint p (r.symm (root p))) := by
  have e (y : Phase h) :
      tint p y * tint p (r y) = color y * color (r y) +
      (if y = root p then 2*color (r y) else 0) +
      (if y = r.symm (root p) then 2*tint p y else 0) := by
    simp only [r.eq_symm_apply]
    simp only [change]
    split_ifs <;> ring
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,Fintype.sum_ite_eq',Fintype.sum_ite_eq']
  ring

end Dipolar.RunPerturbation
