module

public import Continuum.Multipliers

/-!
# Lifting absolutely convergent scalar series to operators
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open scoped ENNReal
open Continuum.Mixer (UnitaryMap)
open Continuum.Multipliers (Acts)
namespace Continuum.MultiplierSeries

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {f g : Ω → ℂ} {x y : Lp ℂ 2 μ}
variable {A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
variable {ι : Type*} {V : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {w : ι → Ω → ℂ}

theorem finite (h : ∀ i, Acts (V i) (w i)) (s : Finset ι) :
    Acts (∑ i ∈ s, V i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Multipliers.zero (μ := μ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact Multipliers.add (h i) ih

theorem tail {c : ι → ℝ} {b : ι → ℂ} {z : ℂ} (h : Summable c) (v : HasSum b z)
    (k : ∀ i, ‖b i‖ ≤ c i) (s : Finset ι) :
    ‖(∑ i ∈ s, b i) - z‖ ≤ (∑' i, c i) - ∑ i ∈ s, c i := by
  rw [norm_sub_rev,← v.tsum_eq,← v.summable.sum_add_tsum_compl (s := s),
    ← h.sum_add_tsum_compl (s := s),add_sub_cancel_left,add_sub_cancel_left]
  exact (v.summable.subtype _).hasSum.norm_le_of_bounded (h.subtype _).hasSum fun i => k i

theorem lift {c : ι → ℝ} (h : ∀ i, Acts (V i) (w i)) (t : Acts A f)
    (m : Summable c) (r : ∀ i, 0 ≤ c i) (l : ∀ i p, ‖w i p‖ ≤ c i)
    (s : ∀ᵐ p ∂μ, HasSum (fun i => w i p) (f p)) : HasSum V A := by
  let g (r : Finset ι) := (∑' i, c i) - ∑ i ∈ r, c i
  have e : Tendsto g atTop (𝓝 0) := by
    have j : Tendsto (fun r : Finset ι => ∑ i ∈ r, c i) atTop (𝓝 (∑' i, c i)) := m.hasSum
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i, c i)).sub j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall ?_) e
  intro u
  have p : 0 ≤ g u := sub_nonneg.mpr (m.sum_le_tsum _ (fun _ _ => r _))
  refine Multipliers.bound (Multipliers.sub (finite h u) t) p ?_
  filter_upwards [s] with x d
  rw [Pi.sub_apply,Finset.sum_apply]
  exact tail m d (fun i => l i x) u

theorem sum {c : ι → ℂ} (h : ∀ i, Acts (V i) (w i)) (t : Acts A f)
    (m : Summable (fun i => ‖c i‖)) (l : ∀ i p, ‖w i p‖ ≤ 1)
    (s : ∀ᵐ p ∂μ, HasSum (fun i => c i * w i p) (f p)) :
    HasSum (fun i => c i • V i) A := by
  refine lift (fun i => Multipliers.scale (h i) (c i)) t m
    (fun _ => norm_nonneg _) (fun i p => ?_) s
  rw [Pi.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (l i p)

end Continuum.MultiplierSeries
