module

public import Thermal.Cavity
public import Thermal.Concentration

/-!
# Spin laws on finite sets of allowed configurations

Two finite facts suffice here. A spin flip whose two endpoints
are legal gives the balance identity. An embedded subtable where
the spin has its reference value gives a lower bound on agreement.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Real Thermal.Specification Thermal.Cavity

namespace Thermal.TableLaw

variable {I : Type} [Countable I] [DecidableEq I]
variable (T : Table (Config I)) (live : T.states.Nonempty)

def prob (x : Config I) := exp (T.score x) / exp (logSum T)

omit [Countable I] [DecidableEq I] in
theorem positive (x : Config I) : 0 < prob T x := div_pos (exp_pos _) (exp_pos _)

include live in
omit [Countable I] [DecidableEq I] in
theorem unit : ∑ x ∈ T.states, prob T x = 1 := by
  unfold prob
  rw [← sum_div,recover live]
  exact div_self (Cavity.positive _ live).ne'

def law (t : T.states.Nonempty) : ProbabilityMeasure (Config I) :=
  ⟨∑ x ∈ T.states, ENNReal.ofReal (prob T x) • Measure.dirac x, by
    constructor
    simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (positive T x).le),
      unit T t, ENNReal.ofReal_one]⟩

omit [DecidableEq I] in
theorem mean (f : Config I → ℝ) :
    (∫ x, f x ∂(law T live : Measure (Config I))) =
      ∑ x ∈ T.states, prob T x * f x := by
  change (∫ x, f x ∂(∑ x ∈ T.states, ENNReal.ofReal (prob T x) • Measure.dirac x)) = _
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (positive T _).le, smul_eq_mul]
  · intro x _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

def flips (P : Pair I) (β : ℝ) (i : I) :=
  ∀ x ∈ T.states, flip i x ∈ T.states ∧
    T.score (flip i x) = T.score x + 2*β*row P i x

theorem balance {P : Pair I} {β : ℝ} {i : I} (v : flips T P β i) :
    balanced P β i (law T live) := by
  intro f _
  rw [mean,mean]
  refine sum_bij (fun x _ => flip i x) (fun x h => (v x h).1)
    (fun _ _ _ _ k => (show Function.Involutive (flip i) from flip_flip i).injective k)
    (fun x h => ⟨flip i x,(v x h).1,flip_flip i x⟩) ?_
  intro x h
  have e := (v (flip i x) (v x h).1).2
  rw [Specification.flip_flip] at e
  unfold prob
  rw [e,exp_add]
  ring

def agrees (R : Table (Config I)) (q : Config I) (i : I) :=
  R.states ⊆ T.states ∧ ∀ x ∈ R.states, x i = q i ∧ R.score x ≤ T.score x

omit [DecidableEq I] in
theorem pin {R : Table (Config I)} {q : Config I} {i : I}
    (h : R.states.Nonempty) (g : agrees T R q i) :
    errorAt q i (law T live) ≤ 1 - exp (logSum R) / exp (logSum T) := by
  unfold errorAt
  rw [mean,← unit T live,le_sub_comm,← sum_sub_distrib,recover h]
  unfold Cavity.mass
  rw [sum_div]
  refine (sum_le_sum (s := R.states) (g := fun x => prob T x - prob T x*mismatch q i x)
    (fun x e => ?_)).trans (sum_le_sum_of_subset_of_nonneg g.1 ?_)
  · obtain ⟨a,b⟩ := g.2 x e
    simp only [mismatch,a,↓reduceIte,mul_zero,sub_zero]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr b) (exp_pos _).le
  · intro x _ _
    unfold mismatch
    split <;> simp [(positive T x).le]

/-- All sites of a finite test must use the same law. -/
theorem infinite {P : Pair I} {β ε : ℝ} {q : Config I}
    (a : ∀ S : Finset I, ∃ μ : ProbabilityMeasure (Config I),
      ∀ i ∈ S, balanced P β i μ ∧ errorAt q i μ ≤ ε) :
    ∃ μ : ProbabilityMeasure (Config I), IsGibbs P β μ ∧ ∀ i, errorAt q i μ ≤ ε := by
  let C (i : I) := {μ | balanced P β i μ} ∩ {μ | errorAt q i μ ≤ ε}
  have closed (i : I) : IsClosed (C i) :=
    (closed_balanced P β i).inter
      (isClosed_le (continuous_mean (continuous_mismatch q i)) continuous_const)
  obtain ⟨μ,_,h⟩ := isCompact_univ.inter_iInter_nonempty C closed (by
    intro S
    obtain ⟨ν,k⟩ := a S
    exact ⟨ν,Set.mem_univ _,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (k i)⟩)
  exact ⟨μ,balanced_gibbs P β (fun i => (Set.mem_iInter.mp h i).1),
    fun i => (Set.mem_iInter.mp h i).2⟩

end Thermal.TableLaw
