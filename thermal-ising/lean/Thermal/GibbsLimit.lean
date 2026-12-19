module

public import Thermal.Specification

/-!
# Conditional resampling on all finite sets

Removing the Boltzmann factor of a block makes its spins invariant
under independent flips. Average over the flip group, then restore
the factor. This proves the full finite-block equations on continuous
test functions without a range cutoff or an assumed infinite-volume law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Finset
open Thermal.Grid
namespace Thermal.Specification

variable {I : Type} [Countable I] [DecidableEq I]
    (P : Pair I) (β : ℝ) (A : Finset I)

def resample (f : Config I → ℝ) (x : Config I) : ℝ :=
  ∑ y, prob P β A x y * f (patch A x y)

/-- The Dobrushin–Lanford–Ruelle equations in weak form. Resampling
the interior of any finite block preserves the law. The exterior in
the kernel is the actual configuration outside the block. -/
def IsGibbs (μ : ProbabilityMeasure (Config I)) : Prop :=
  ∀ (B : Finset I) (f : Config I → ℝ), Continuous f →
    (∫ x, f x ∂(μ : Measure (Config I))) =
      ∫ x, resample P β B f x ∂(μ : Measure (Config I))

omit [Countable I] in
theorem continuous_patch (y : Config A) : Continuous fun x => patch A x y := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ A
  · simp only [patch, dite_eq_left h]
    exact continuous_const
  · simp only [patch, dite_eq_right h]
    exact continuous_apply i

omit [Countable I] in
theorem continuous_resample {f : Config I → ℝ} (hf : Continuous f) :
    Continuous (resample P β A f) := by
  have hm (y : Config A) : Continuous fun x => mass P β A x y :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_energy P A).comp (continuous_patch A y)))
  exact continuous_finsetSum _ fun y _ =>
    ((hm y).div (continuous_finsetSum _ fun z _ => hm z)
      (fun x => (sum_pos (fun z _ => mass_pos P β A x z) univ_nonempty).ne')).mul
      (hf.comp (continuous_patch A y))

omit [Countable I] in
theorem resample_patch (x : Config I) (y : Config A) (f : Config I → ℝ) :
    resample P β A f (patch A x y) = resample P β A f x := by
  have eq (z : Config A) : patch A (patch A x y) z = patch A x z := by
    ext i; by_cases h : i ∈ A <;> simp [patch,h]
  simp only [resample, prob, mass, eq]

def toggle (S : Finset I) (x : Config I) : Config I :=
  fun j => if j ∈ S then !x j else x j

omit [Countable I] in
theorem continuous_toggle (S : Finset I) : Continuous (toggle S) := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := fun b : Bool => if i ∈ S then !b else b)).comp
    (continuous_apply i)

variable {μ : ProbabilityMeasure (Config I)}

omit [Countable I] in
theorem tilt_invariant (h : ∀ i, balanced P β i μ)
    {S : Finset I} (sub : S ⊆ A) (g : Config I → ℝ) (hg : Continuous g) :
    (∫ x, Real.exp (β * energy P A x) * g (toggle S x) ∂(μ : Measure (Config I))) =
    ∫ x, Real.exp (β * energy P A x) * g x ∂(μ : Measure (Config I)) := by
  induction S using Finset.induction_on with
  | empty =>
    have ee (x : Config I) : toggle ∅ x = x := by ext i; simp [toggle]
    simp only [ee]
  | @insert i S hi ih =>
    have one := h i (fun x => Real.exp (β * energy P A (flip i x)) * g (toggle S x))
      ((Real.continuous_exp.comp (continuous_const.mul
        ((continuous_energy P A).comp (continuous_flip i)))).mul (hg.comp (continuous_toggle S)))
    have iden (x : Config I) : toggle S (flip i x) = toggle (insert i S) x := by
      ext j
      by_cases e : j = i
      · subst j; simp [toggle,flip,hi]
      · simp [toggle,flip,e]
    have inside : i ∈ A := sub (mem_insert_self _ _)
    have e (x : Config I) : Real.exp (2 * β * row P i x) *
        (Real.exp (β * energy P A (flip i x)) * g (toggle S x)) =
          Real.exp (β * energy P A x) * g (toggle S x) := by
      rw [← mul_assoc, ← Real.exp_add, energy_flip P inside]
      congr 2
      ring
    simp only [flip_flip,iden,e] at one
    exact one.trans (ih (Subset.trans (subset_insert _ _) sub))

def changed (y : Config A) := A.filter fun i => ∃ h : i ∈ A, y ⟨i,h⟩ = true

omit [Countable I] in
theorem sum_over_flips (x : Config I) (g : Config I → ℝ) :
    (∑ y : Config A, g (toggle (changed A y) x)) =
      ∑ z : Config A, g (patch A x z) := by
  let act := fun (y : Config A) (j : A) => if y j then !x j else x j
  have inv : Involutive act := by
    intro y
    ext j
    unfold act
    cases y j <;> cases x j <;> rfl
  refine sum_bijective act inv.bijective (fun y => by simp) ?_
  intro y _
  apply congrArg g
  ext i
  by_cases hi : i ∈ A
  · simp [toggle,changed,patch,hi,act]
  · simp [toggle,changed,patch,hi]

theorem balanced_gibbs (h : ∀ i, balanced P β i μ) : IsGibbs P β μ := by
  intro B f hf
  let d := fun x => f x - resample P β B f x
  let g := fun x => Real.exp (-β * energy P B x) * d x
  have hd : Continuous d := hf.sub (continuous_resample P β B hf)
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_energy P B))).mul hd
  have cancel (x : Config I) : Real.exp (β * energy P B x) * g x = d x := by
    unfold g
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  have zero (x : Config I) : (∑ y : Config B, g (toggle (changed B y) x)) = 0 := by
    rw [sum_over_flips]
    let Z := ∑ y, mass P β B x y
    have hz : 0 < Z := sum_pos (fun y _ => mass_pos P β B x y) univ_nonempty
    have a (y : Config B) : g (patch B x y) =
        Z * (prob P β B x y * f (patch B x y)) - mass P β B x y * resample P β B f x := by
      unfold g d
      rw [resample_patch P β]
      change mass P β B x y * (f (patch B x y) - _) =
        Z * (mass P β B x y / Z * f (patch B x y)) - _
      field_simp
    simp_rw [a]
    rw [sum_sub_distrib, ← mul_sum, ← sum_mul]
    exact sub_self _
  let W (y : Config B) (x : Config I) :=
    Real.exp (β * energy P B x) * g (toggle (changed B y) x)
  have iw (y : Config B) : Integrable (W y) (μ : Measure (Config I)) := by
    have c : Continuous (W y) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_energy P B))).mul
        (hg.comp (continuous_toggle _))
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (y : Config B) : (∫ x, W y x ∂(μ : Measure (Config I))) =
      ∫ x, d x ∂(μ : Measure (Config I)) := by
    have r := tilt_invariant P β B h (filter_subset _ B : changed B y ⊆ B) g hg
    simp only [cancel] at r
    exact r
  have sum := integral_finsetSum univ (f := W) (fun y _ => iw y)
  have wz (x : Config I) : (∑ y, W y x) = 0 := by
    unfold W
    rw [← mul_sum, zero, mul_zero]
  simp only [wz,integral_zero,e,sum_const,card_univ,nsmul_eq_mul] at sum
  have dz := (mul_eq_zero.mp sum.symm).resolve_left (by positivity)
  unfold d at dz
  rw [integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_resample P β B hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] at dz
  exact sub_eq_zero.mp dz

theorem exists_gibbs : ∃ μ : ProbabilityMeasure (Config I), IsGibbs P β μ := by
  obtain ⟨μ,h⟩ := exists_balanced P β
  exact ⟨μ, balanced_gibbs P β h⟩

/-- The untruncated inverse-cube interaction on the square lattice. -/
theorem dipolar_gibbs (J β : ℝ) :
    ∃ μ : ProbabilityMeasure (Config (Site 2)), IsGibbs (dipolar J) β μ :=
  exists_gibbs (dipolar J) β

end Thermal.Specification
