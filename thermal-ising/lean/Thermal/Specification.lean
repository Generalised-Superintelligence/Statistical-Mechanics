module

public import Thermal.Field
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Tactic

/-!
# Infinite-volume equations for a summable Ising interaction

First impose detailed balance at each site. The constraints are weakly
closed since the full infinite field is continuous in the product topology.
Finite families of constraints have exact solutions with any fixed exterior.
Compactness then gives a law satisfying them all at once.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Function
open Thermal.Cuts Thermal.Grid
namespace Thermal.Specification

variable {I : Type} [Countable I] [DecidableEq I]
abbrev Config (I : Type) := I → Bool

def flip (i : I) (x : Config I) : Config I := fun j => if j = i then !x j else x j

omit [Countable I] in
theorem flip_flip (i : I) (x : Config I) : flip i (flip i x) = x := by
  ext j
  by_cases e : j = i <;> simp [flip,e]

omit [Countable I] in
theorem continuous_flip (i : I) : Continuous (flip i) := by
  apply continuous_pi
  intro j
  exact (continuous_of_discreteTopology (f := fun b : Bool => if j = i then !b else b)).comp
    (continuous_apply j)

omit [Countable I] [DecidableEq I] in
theorem continuous_sign (i : I) : Continuous fun x : Config I => sign x i :=
  (continuous_of_discreteTopology (f := fun b : Bool => if b then (-1:ℝ) else 1)).comp
    (continuous_apply i)

structure Pair (I : Type) where
  K : I → I → ℝ
  sym : ∀ i j, K i j = K j i
  diagonal : ∀ i, K i i = 0
  finite : ∀ i, Summable (fun j => |K i j|)

variable (P : Pair I) (β : ℝ)

def bond (x : Config I) (i j : I) := P.K i j * sign x i * sign x j

omit [Countable I] [DecidableEq I] in
theorem bond_norm (x : Config I) (i j : I) : ‖bond P x i j‖ = |P.K i j| := by
  simp only [bond, Real.norm_eq_abs, abs_mul, sign]
  split <;> split <;> simp

omit [Countable I] [DecidableEq I] in
theorem summable_bond (x : Config I) (i : I) : Summable (bond P x i) :=
  (P.finite i).of_norm_bounded fun j => (bond_norm P x i j).le

def row (i : I) (x : Config I) : ℝ := ∑' j, bond P x i j

omit [Countable I] [DecidableEq I] in
theorem continuous_row (i : I) : Continuous (row P i) := by
  exact continuous_tsum (f := fun j (x : Config I) => bond P x i j)
    (fun j => (continuous_const.mul (continuous_sign i)).mul (continuous_sign j))
    (P.finite i) fun j x => (bond_norm P x i j).le

/-- Internal bonds occur twice in the row sum and boundary bonds once. -/
def energy (A : Finset I) (x : Config I) : ℝ :=
  (∑ i ∈ A, row P i x) - (∑ i ∈ A, ∑ j ∈ A, bond P x i j) / 2

omit [Countable I] [DecidableEq I] in
theorem continuous_energy (A : Finset I) : Continuous (energy P A) := by
  unfold energy bond
  exact (continuous_finsetSum _ (fun i _ => continuous_row P i)).sub
    ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (continuous_sign i)).mul (continuous_sign j)).div_const _)

omit [Countable I] in
theorem energy_flip {A : Finset I} {i : I} (hi : i ∈ A) (x : Config I) :
    energy P A (flip i x) = energy P A x - 2 * row P i x := by
  have each (j k : I) : bond P (flip i x) j k - bond P x j k =
      (if j = i then -2 * bond P x i k else 0) +
      (if k = i then -2 * bond P x i j else 0) := by
    by_cases a : j = i <;> by_cases b : k = i
    · subst j k; simp [bond,P.diagonal]
    · subst j
      unfold bond sign flip
      simp only [ite_true, b, ite_false]
      cases x i <;> cases x k <;> norm_num <;> ring
    · subst k
      unfold bond sign flip
      rw [P.sym j i]
      simp only [ite_true, a, ite_false]
      cases x i <;> cases x j <;> norm_num <;> ring
    · simp [bond, sign, flip, a, b]
  have dr (j : I) : row P j (flip i x) - row P j x =
      (if j = i then -2 * row P i x else 0) + (-2 * bond P x i j) := by
    unfold row
    rw [← (summable_bond P _ j).tsum_sub (summable_bond P _ j)]
    simp_rw [each j]
    by_cases a : j = i
    · simp only [a, ite_true]
      rw [(((summable_bond P x i).mul_left (-2))).tsum_add
        (summable_of_ne_finset_zero (s := {i}) (by intro k hk; simp [show k ≠ i by simpa using hk])), tsum_ite_eq, tsum_mul_left]
    · simp [a,tsum_ite_eq]
  have ds (j : I) : (∑ k ∈ A, bond P (flip i x) j k) - (∑ k ∈ A, bond P x j k) =
      (if j = i then -2 * (∑ k ∈ A, bond P x i k) else 0) + (-2 * bond P x i j) := by
    rw [← sum_sub_distrib]
    simp_rw [each j]
    rw [sum_add_distrib]
    by_cases a : j = i <;> simp [a, hi, mul_sum]
  have r := sum_congr (s₁ := A) rfl (fun j _ => dr j)
  have b := sum_congr (s₁ := A) rfl (fun j _ => ds j)
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', hi, ite_true, ← mul_sum] at r b
  unfold energy
  linarith only [r,b]

/-- Test the change of variables at one site against every continuous observable. -/
def balanced (i : I) (μ : ProbabilityMeasure (Config I)) : Prop :=
  ∀ f : Config I → ℝ, Continuous f →
    (∫ x, f (flip i x) ∂(μ : Measure (Config I))) =
      ∫ x, Real.exp (2 * β * row P i x) * f x ∂(μ : Measure (Config I))

omit [DecidableEq I] in
theorem continuous_mean {f : Config I → ℝ} (hf : Continuous f) :
    Continuous fun μ : ProbabilityMeasure (Config I) => ∫ x, f x ∂(μ : Measure (Config I)) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (show Tendsto (fun ν : ProbabilityMeasure (Config I) => ν) (𝓝 μ) (𝓝 μ) from tendsto_id))
    (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)

theorem closed_balanced (i : I) : IsClosed {μ | balanced P β i μ} := by
  unfold balanced
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_eq
    (continuous_mean (hf.comp (continuous_flip i)))
    (continuous_mean ((Real.continuous_exp.comp (continuous_const.mul (continuous_row P i))).mul hf))

/-- A finite-volume distribution realized as a measure on the entire spin space. -/
def patch (A : Finset I) (η : Config I) (y : Config A) : Config I :=
  fun j => if h : j ∈ A then y ⟨j,h⟩ else η j

def mass (A : Finset I) (η : Config I) (y : Config A) :=
  Real.exp (-β * energy P A (patch A η y))

def prob (A : Finset I) (η : Config I) (y : Config A) :=
  mass P β A η y / ∑ z, mass P β A η z

omit [Countable I] in
theorem mass_pos (A : Finset I) (η : Config I) (y : Config A) : 0 < mass P β A η y :=
  Real.exp_pos _

omit [Countable I] in
theorem prob_pos (A : Finset I) (η : Config I) (y : Config A) : 0 < prob P β A η y :=
  div_pos (mass_pos P β A η y) (sum_pos (fun z _ => mass_pos P β A η z) univ_nonempty)

omit [Countable I] in
theorem prob_sum (A : Finset I) (η : Config I) : ∑ y, prob P β A η y = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (sum_pos (fun z _ => mass_pos P β A η z) univ_nonempty).ne'

def finiteLaw (A : Finset I) (η : Config I) : ProbabilityMeasure (Config I) :=
  ⟨∑ y, ENNReal.ofReal (prob P β A η y) • Measure.dirac (patch A η y), by
    constructor
    simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => (prob_pos P β A η y).le),
      prob_sum, ENNReal.ofReal_one]⟩

theorem mean_finiteLaw (A : Finset I) (η : Config I) (f : Config I → ℝ) :
    (∫ x, f x ∂(finiteLaw P β A η : Measure (Config I))) =
    ∑ y, prob P β A η y * f (patch A η y) := by
  change (∫ x, f x ∂(∑ y, ENNReal.ofReal (prob P β A η y) • Measure.dirac (patch A η y))) = _
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (prob_pos P β A η _).le, smul_eq_mul]
  · intro y _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

omit [Countable I] in
theorem patch_flip {A : Finset I} (i : A) (η : Config I) (y : Config A) :
    patch A η (flip i y) = flip i.val (patch A η y) := by
  ext j
  by_cases e : j = i.val
  · subst j; simp [patch,flip,i.property]
  · by_cases h : j ∈ A
    · simp [patch,flip,e,h,show (⟨j,h⟩ : A) ≠ i from fun a => e (congrArg Subtype.val a)]
    · simp [patch,flip,e,h]

theorem finite_balanced {A : Finset I} (η : Config I) {i : I} (hi : i ∈ A) :
    balanced P β i (finiteLaw P β A η) := by
  intro f _
  rw [mean_finiteLaw,mean_finiteLaw]
  let k : A := ⟨i,hi⟩
  refine sum_bijective (flip k) (show Involutive (flip k) from flip_flip k).bijective
    (fun y => by simp) ?_
  intro y _
  rw [patch_flip]
  change prob P β A η y * f (flip i (patch A η y)) = prob P β A η (flip k y) *
    (Real.exp (2 * β * row P i (flip i (patch A η y))) * f (flip i (patch A η y)))
  have e := energy_flip P hi (flip i (patch A η y))
  rw [flip_flip] at e
  unfold prob
  rw [show mass P β A η (flip k y) = Real.exp (-β * energy P A (flip i (patch A η y))) by
    rw [mass,patch_flip]]
  rw [mass, e, show -β * (energy P A (flip i (patch A η y)) -
      2 * row P i (flip i (patch A η y))) =
      -β * energy P A (flip i (patch A η y)) + 2 * β * row P i (flip i (patch A η y)) by ring,
      Real.exp_add]
  ring

theorem exists_balanced : ∃ μ : ProbabilityMeasure (Config I), ∀ i, balanced P β i μ := by
  obtain ⟨μ,_,h⟩ := isCompact_univ.inter_iInter_nonempty
    (fun i => {μ | balanced P β i μ}) (closed_balanced P β)
    (fun A => ⟨finiteLaw P β A (fun _ => false), Set.mem_univ _,
      Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi =>
        finite_balanced P β _ hi⟩)
  exact ⟨μ, Set.mem_iInter.mp h⟩

def dipolar (J : ℝ) : Pair (Site 2) where
  K i j := physical 2 3 J (i - j)
  sym i j := by simp only [physical,rad_sub,dist_comm (xy i) (xy j)]
  diagonal i := by unfold physical; rw [rad_sub,dist_self]; norm_num
  finite i := by
    have h := physical_sum 2 J (q := 2) (by norm_num)
    simpa only [show (2:ℝ)+1=3 by norm_num, Function.comp_def, Equiv.subLeft_apply] using
      (Equiv.subLeft i).summable_iff.mpr h

end Thermal.Specification
