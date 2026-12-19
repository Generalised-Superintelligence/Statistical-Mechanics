module

public import Thermal.Pure

/-!
# Extremality from exterior decorrelation

For a Gibbs law, resampling a block is the orthogonal projection onto
observables of the exterior. Its correlation with the original test is a
variance. A nontrivial mixture forces this variance to stay positive for
some test, independently of the block. This argument applies to the
original law and so retains its entire mean profile.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open Thermal.Specification Thermal.Pure

namespace Thermal.Mixing

variable {I : Type} [Countable I] [DecidableEq I] {P : Pair I} {β : ℝ}

omit [DecidableEq I] in
theorem integrable_test (μ : Law I) (f : Test I) :
    Integrable f (μ : Measure (Config I)) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [DecidableEq I] in
theorem square_mean (μ : Law I) (f : Test I) :
    (means μ f)^2 ≤ means μ (f * f) := by
  let m := means μ f
  let ν := (μ : Measure (Config I))
  have hi : Integrable f ν := integrable_test μ f
  have hs : Integrable (fun x => f x * f x) ν := integrable_test μ (f * f)
  have bound := integral_mono ((hi.const_mul (2*m)).sub (integrable_const (m^2))) hs
    (show (fun x => 2*m*f x - m^2) ≤ fun x => f x*f x from
      fun x => by dsimp; nlinarith [sq_nonneg (f x - m)])
  change (∫ x, 2*m*f x - m^2 ∂ν) ≤ ∫ x, f x*f x ∂ν at bound
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at bound
  change 2*m*m - m^2 ≤ means μ (f*f) at bound
  change m^2 ≤ _
  linarith

def conditional (P : Pair I) (β : ℝ) (A : Finset I) (f : Test I) : Test I :=
  ⟨resample P β A f, continuous_resample P β A f.continuous⟩

/-- A continuous test that ignores all spins in A. -/
def Exterior (A : Finset I) (g : Test I) : Prop :=
  ∀ x y, g (patch A x y) = g x

omit [Countable I] in
theorem conditional_exterior (P : Pair I) (β : ℝ) (A : Finset I) (f : Test I) :
    Exterior A (conditional P β A f) := fun x y => resample_patch P β A x y f

omit [Countable I] in
theorem conditional_bound (P : Pair I) (β : ℝ) (A : Finset I) (f : Test I) (x : Config I) :
    ‖conditional P β A f x‖ ≤ ‖f‖ := by
  change ‖∑ y, prob P β A x y * f (patch A x y)‖ ≤ _
  calc
    _ ≤ ∑ y, ‖prob P β A x y * f (patch A x y)‖ := norm_sum_le _ _
    _ ≤ ∑ y, prob P β A x y * ‖f‖ := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (prob_pos P β A x y)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (prob_pos P β A x y).le
    _ = _ := by rw [← Finset.sum_mul,prob_sum,one_mul]

variable {μ ν ρ : Law I}

omit [Countable I] in
theorem conditional_mean (hμ : IsGibbs P β μ) (A : Finset I) (f : Test I) :
    means μ (conditional P β A f) = means μ f := (hμ A f f.continuous).symm

omit [Countable I] in
theorem projection (hμ : IsGibbs P β μ) (A : Finset I) (f g : Test I) (hg : Exterior A g) :
    means μ (f * g) = means μ (conditional P β A f * g) := by
  refine (hμ A (f * g : Test I) (f*g).continuous).trans ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (∑ y, prob P β A x y * (f (patch A x y) * g (patch A x y))) =
    (∑ y, prob P β A x y * f (patch A x y)) * g x
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [hg x y,mul_assoc]

def cov (μ : Law I) (f g : Test I) := means μ (f*g) - means μ f * means μ g

/-- A mixture with distinct component expectations is detectable
arbitrarily far outside a finite block. -/
theorem mixture_lower_bound (hμ : IsGibbs P β μ) (hν : IsGibbs P β ν)
    (hρ : IsGibbs P β ρ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (sum : a+b=1)
    (mix : ∀ f, a * means ν f + b * means ρ f = means μ f)
    (f : Test I) (A : Finset I) :
    a*b*(means ν f - means ρ f)^2 ≤ cov μ f (conditional P β A f) := by
  let g := conditional P β A f
  have lower := add_le_add (mul_le_mul_of_nonneg_left (square_mean ν g) ha.le)
    (mul_le_mul_of_nonneg_left (square_mean ρ g) hb.le)
  rw [mix, show means ν g = _ from conditional_mean hν A f,
    show means ρ g = _ from conditional_mean hρ A f] at lower
  unfold cov
  rw [projection hμ A f _ (conditional_exterior _ _ _ _),conditional_mean hμ,← mix f]
  have alg (x y : ℝ) :
      a*b*(x-y)^2 = a*x^2+b*y^2 - (a*x+b*y)*(a*x+b*y) := by
    rw [show b = 1-a by linarith]; ring
  rw [alg]
  exact sub_le_sub lower le_rfl

/-- Uniform decorrelation from bounded continuous exterior tests. -/
def TailMixing (μ : Law I) : Prop :=
  ∀ f : Test I, ∀ B : ℝ, ∀ ε : ℝ, 0 < ε → ∃ A : Finset I,
    ∀ g : Test I, Exterior A g → (∀ x, ‖g x‖ ≤ B) → |cov μ f g| < ε

theorem pure_of_mixing (hμ : IsGibbs P β μ) (decay : TailMixing μ) : IsPure P β μ := by
  refine ⟨hμ,?_⟩
  intro ν ρ hν hρ a b ha hb sum mix
  have same (f : Test I) : means ν f = means ρ f := by
    by_contra bad
    obtain ⟨A,hA⟩ := decay f ‖f‖ (a*b*(means ν f - means ρ f)^2)
      (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr bad)))
    have hi := hA _ (conditional_exterior P β A f) (conditional_bound P β A f)
    exact (not_lt_of_ge (mixture_lower_bound hμ hν hρ ha hb sum mix f A))
      (lt_of_le_of_lt (le_abs_self _) hi)
  have e : ν = ρ := means_injective (funext same)
  subst ρ
  have v : ν = μ := means_injective (funext fun f => by
    rw [← mix,← add_mul,sum,one_mul])
  exact ⟨v,v⟩

end Thermal.Mixing
