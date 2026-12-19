module

public import Continuum.EndpointShells

/-!
# An endpoint mass estimate implies the weighted shift bound
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole (line re im)
open Continuum.LogisticResolvent (den R scale slope)
open Continuum.LogisticTransform (ray path)
open Continuum.ResolventWeight (weight loss)
open Continuum.LogisticContour (Test)
open Continuum.LogisticTransform (path_finite ray_finite)
open Continuum.TestDerivative (kernel)
open Continuum.ShiftTransform (Shift G)
open Continuum.EndpointShells (r shell major)
namespace Continuum.EndpointShift

structure Tails (μ : Measure ℝ) (g : ℝ → ℂ) (p M : ℝ) : Prop where
  supported : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) 1
  measurable : Measurable g
  integrable : Integrable g μ
  left : ∀ v ∈ Ioc (0:ℝ) 1, (∫ t in Icc (0:ℝ) v, ‖g t‖ ∂μ) ≤ M*v^(1-p)
  right : ∀ v ∈ Ioc (0:ℝ) 1, (∫ t in Icc (1-v) 1, ‖g t‖ ∂μ) ≤ M*v^(1-p)

variable {μ : Measure ℝ} {g : ℝ → ℂ} {q w M : ℝ}
variable {p : ℝ}

theorem bound (e : Tails μ g p M) (n : ℕ) :
    (∫ t in shell n, ‖g t‖ ∂μ) ≤ 2*M*(r n)^(1-p) := by
  let f := fun t => ‖g t‖
  let a := Icc (0:ℝ) (r n)
  let b := Icc (1-r n) 1
  have h : Integrable (a.indicator f) μ := e.integrable.norm.indicator measurableSet_Icc
  have j : Integrable (b.indicator f) μ := e.integrable.norm.indicator measurableSet_Icc
  have k : (∫ t in shell n, f t ∂μ) ≤ ∫ t, a.indicator f t + b.indicator f t ∂μ := by
    rw [← integral_indicator (EndpointShells.measurable n)]
    refine integral_mono (e.integrable.norm.indicator (EndpointShells.measurable n)) (h.add j) ?_
    intro t
    have x : 0 ≤ a.indicator f t := indicator_nonneg (fun s _ => norm_nonneg _) _
    have y : 0 ≤ b.indicator f t := indicator_nonneg (fun s _ => norm_nonneg _) _
    by_cases l : t ∈ shell n
    · rw [indicator_of_mem l]
      rcases EndpointShells.ends l with z|z
      · exact (indicator_of_mem z f).symm.le.trans (le_add_of_nonneg_right y)
      · exact (indicator_of_mem z f).symm.le.trans (le_add_of_nonneg_left x)
    rw [indicator_of_notMem l]
    exact add_nonneg x y
  rw [integral_add h j,integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc] at k
  have z : r n ∈ Ioc (0:ℝ) 1 :=
    ⟨EndpointShells.positive n,by simpa [r] using EndpointShells.mono (Nat.zero_le n)⟩
  exact k.trans ((add_le_add (e.left _ z) (e.right _ z)).trans (le_of_eq (by ring)))

def test (g : ℝ → ℂ) (q t : ℝ) := weight q t * ‖g t‖

theorem local_mass (e : Tails μ g (q/2) M) (p : q < 1) (n : ℕ) :
    IntegrableOn (test g q) (shell n) μ ∧
      (∫ x in shell n, ‖test g q x‖ ∂μ) ≤ major q M n := by
  have m : Measurable (test g q) := by
    refine Measurable.mul ?_ e.measurable.norm
    unfold weight
    fun_prop
  have i := e.integrable.norm.integrableOn (s := shell n) |>.const_mul ((r n*(1/4))^(q-1))
  have a : ∀ᵐ t ∂μ.restrict (shell n), ‖test g q t‖ ≤ (r n*(1/4))^(q-1) * ‖g t‖ := by
    filter_upwards [ae_restrict_mem (EndpointShells.measurable n)] with t k
    rw [test,Real.norm_of_nonneg (mul_nonneg
      (ResolventWeight.positive (EndpointShells.inside k) _).le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (EndpointShells.weight_le k p) (norm_nonneg _)
  have u := i.mono' m.aestronglyMeasurable a
  refine ⟨u,(integral_mono_ae u.norm i a).trans ?_⟩
  rw [integral_const_mul,← EndpointShells.identity]
  have v := EndpointShells.positive n
  exact mul_le_mul_of_nonneg_left (bound e n) (by positivity)

theorem weighted (e : Tails μ g (q/2) M) (p : q ∈ Ioo (0:ℝ) 1) :
    Shift μ g q (∑' n, major q M n) := by
  have b := local_mass e p.2
  have r := EndpointShells.summable p.1 M
  have a : Summable (fun n => ∫ x in shell n, ‖test g q x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun n => (b n).2) r
  have i := integrableOn_iUnion_of_summable_integral_norm (fun n => (b n).1) a
  have h : (⋃ n, shell n) =ᵐ[μ] univ := by
    rw [EndpointShells.cover]
    filter_upwards [e.supported] with t k
    exact ⟨fun _ => trivial,fun _ => k⟩
  have c := integrableOn_univ.mp ((integrableOn_congr_set_ae h).mp i)
  refine ⟨p,e.supported,e.measurable,c,?_⟩
  refine (integral_mono c c.norm (fun x => by rw [Real.norm_eq_abs];exact le_abs_self _)).trans ?_
  have s := hasSum_integral_iUnion EndpointShells.measurable EndpointShells.disjoint i.norm
  rw [setIntegral_congr_set h,setIntegral_univ] at s
  rw [← s.tsum_eq]
  exact a.tsum_le_tsum (fun n => (b n).2) r

end Continuum.EndpointShift
