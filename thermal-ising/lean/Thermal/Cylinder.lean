module

public import Thermal.Mixing

/-!
# Cylinder tests suffice to obtain an extremal Gibbs limit

Cut an observable off by replacing the spins outside a finite set with
a fixed configuration. This preserves its supremum bound and preserves
independence from any given interior. Directed dominated convergence
then avoids any rate assumption on the growth of the test support.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Thermal.Specification Thermal.Pure
namespace Thermal.Mixing

variable {I : Type} [Countable I] [DecidableEq I]

def LocalOn (S : Finset I) (f : Test I) : Prop :=
  ∀ x y : Config I, (∀ i ∈ S, x i = y i) → f x = f y

def trim (S : Finset I) (x : Config I) : Config I :=
  fun i => if i ∈ S then x i else false

omit [Countable I] in
theorem continuous_trim (S : Finset I) : Continuous (trim S) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simpa only [trim,ite_eq_left hi] using (continuous_apply i : Continuous fun x : Config I => x i)
  · simp [trim,hi,continuous_const]

def restrictTest (S : Finset I) (f : Test I) : Test I :=
  ⟨fun x => f (trim S x), f.continuous.comp (continuous_trim S)⟩

omit [Countable I] in
theorem local_restrict (S : Finset I) (f : Test I) : LocalOn S (restrictTest S f) := by
  intro x y h
  apply congrArg f
  ext i
  by_cases hi : i ∈ S
  · simp [trim,hi,h i hi]
  · simp [trim,hi]

omit [Countable I] in
theorem exterior_restrict (S : Finset I) {A : Finset I} {f : Test I} (h : Exterior A f) :
    Exterior A (restrictTest S f) := by
  intro x y
  let z := fun j : A => if j.val ∈ S then y j else false
  have e : trim S (patch A x y) = patch A (trim S x) z := by
    funext i
    by_cases hi : i ∈ A <;> simp [patch,trim,z,hi]
  exact (congrArg f e).trans (h _ _)

omit [Countable I] in
theorem trim_tendsto (x : Config I) : Tendsto (fun S : Finset I => trim S x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset I)] with S h
  exact (ite_eq_left (show i ∈ S from h (Finset.mem_singleton_self i))).symm

theorem restrict_limit (μ : Law I) (f : Test I) :
    Tendsto (fun S : Finset I => means μ (restrictTest S f)) atTop (𝓝 (means μ f)) := by
  refine tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure (Config I)))
    (F := fun S x => restrictTest S f x) (f := f) (fun _ => ‖f‖)
    (Eventually.of_forall fun S => (restrictTest S f).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun S => Eventually.of_forall fun x => f.norm_coe_le_norm (trim S x))
    (integrable_const _) (Eventually.of_forall fun x => ?_)
  exact (f.continuous.tendsto x).comp (trim_tendsto x)

theorem restrict_cov_limit (μ : Law I) (f g : Test I) :
    Tendsto (fun S : Finset I => cov μ f (restrictTest S g)) atTop (𝓝 (cov μ f g)) := by
  have h : Tendsto (fun S : Finset I => means μ (f * restrictTest S g))
      atTop (𝓝 (means μ (f*g))) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure (Config I)))
      (F := fun S x => (f * restrictTest S g) x) (f := (f*g : Test I)) (fun _ => ‖f‖ * ‖g‖)
      (Eventually.of_forall fun S => (f * restrictTest S g).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun S => Eventually.of_forall fun x => ?_)
      (integrable_const _) (Eventually.of_forall fun x => ?_)
    · change ‖f x * g (trim S x)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
    · exact tendsto_const_nhds.mul ((g.continuous.tendsto x).comp (trim_tendsto x))
  exact h.sub ((restrict_limit μ g).const_mul (means μ f))

/-- The second test may depend on arbitrarily many sites outside A.
Two-point spin correlation bounds alone do not imply this hypothesis. -/
def CylinderMixing (μ : Law I) : Prop :=
  ∀ (S : Finset I) (f : Test I), LocalOn S f → ∀ ε : ℝ, 0 < ε →
    ∃ A : Finset I, ∀ (T : Finset I) (g : Test I), LocalOn T g → Exterior A g →
      (∀ x, ‖g x‖ ≤ ‖f‖) → |cov μ f g| ≤ ε

theorem pure_of_cylinders {P : Pair I} {β : ℝ} {μ : Law I}
    (hμ : IsGibbs P β μ) (mixing : CylinderMixing μ) : IsPure P β μ := by
  refine ⟨hμ,?_⟩
  intro ν ρ hν hρ a b ha hb sum mix
  have same (S : Finset I) (f : Test I) (hf : LocalOn S f) : means ν f = means ρ f := by
    by_contra bad
    let c := a*b*(means ν f - means ρ f)^2
    have pos : 0 < c := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))
    obtain ⟨A,hA⟩ := mixing S f hf (c/2) (half_pos pos)
    let g := conditional P β A f
    have hi : |cov μ f g| ≤ c/2 := by
      apply le_of_tendsto (restrict_cov_limit μ f g).abs
      exact Eventually.of_forall fun T => hA T _ (local_restrict T g)
        (exterior_restrict T (conditional_exterior P β A f))
        (fun x => conditional_bound P β A f (trim T x))
    have lo : c ≤ cov μ f g := mixture_lower_bound hμ hν hρ ha hb sum mix f A
    exact (not_lt_of_ge (lo.trans ((le_abs_self _).trans hi))) (half_lt_self pos)
  have eq : ν = ρ := means_injective (funext fun f => tendsto_nhds_unique
    ((restrict_limit ν f).congr' (Eventually.of_forall fun S =>
      same S _ (local_restrict S f))) (restrict_limit ρ f))
  subst ρ
  have v : ν = μ := means_injective (funext fun f => by rw [← mix,← add_mul,sum,one_mul])
  exact ⟨v,v⟩

end Thermal.Mixing
