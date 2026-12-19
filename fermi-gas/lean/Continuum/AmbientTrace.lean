module

public import Continuum.RankShift

/-!
# Extending an orthogonal spectral resolution by its null space
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
open Continuum.SpectrumCount (Light)
namespace Continuum.AmbientTrace

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {ι : Type*} {e : ι → H} {w : ι → ℝ}

omit [CompleteSpace H] in
theorem summable (p : Light w) : Summable w := by
  simpa only [Real.rpow_one] using p 1 zero_lt_one

/-- Extending by zero preserves all spectral sums of functions vanishing
at zero, even if the omitted kernel has uncountable dimension. -/
theorem complete (c : IsCompactOperator A) (s : A.IsSymmetric)
    (u : Orthonormal ℂ e) (d : ∀ i, w i ∈ Icc (0:ℝ) 1) (l : Light w)
    (a : ∀ x : H, HasSum (fun i => (w i:ℂ) • (⟪e i,x⟫_ℂ • e i)) (A x)) :
    ∃ t : Spectrum A, RankShift.Admissible t ∧
      ∀ f : ℝ → ℝ, f 0 = 0 → (∑' i, f (t.level i)) = ∑' i, f (w i) := by
  have p := u.linearIndependent.injective
  obtain ⟨S,b,h,k⟩ := ((orthonormal_subtype_range p).mpr u).exists_hilbertBasis_extension
  let j (i : ι) : S := ⟨e i,h (mem_range_self i)⟩
  have q : Function.Injective j := fun _ _ g => p (congrArg Subtype.val g)
  have z (i : ι) : b (j i) = e i := by rw [k]
  let v := Function.extend j w (fun _ => 0)
  have onImage (i : ι) : v (j i) = w i := q.extend_apply _ _ _
  have offImage (x : S) (n : x ∉ range j) : v x = 0 := Function.extend_apply' _ _ x n
  have h₁ (x : S) : v x ∈ Icc (0:ℝ) 1 := by
    by_cases y : x ∈ range j
    · obtain ⟨i,rfl⟩ := y
      rw [onImage]
      exact d i
    rw [offImage _ y]
    exact ⟨le_rfl,zero_le_one⟩
  have h₂ : Light v := by
    intro r r₀
    refine (q.summable_iff ?_).mp ?_
    · intro x n
      rw [offImage _ n,Real.zero_rpow r₀.ne']
    exact (l r r₀).congr fun i => by simp only [Function.comp_apply,onImage]
  have h₃ (x : S) : A (b x) = (v x : ℂ) • b x := by
    refine (a (b x)).unique ?_
    by_cases y : x ∈ range j
    · obtain ⟨i,rfl⟩ := y
      rw [z,onImage]
      refine (hasSum_ite_eq i ((w i:ℂ) • e i)).congr_fun fun m => ?_
      by_cases t : m = i
      · subst m
        rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,u.norm_eq_one,RCLike.ofReal_one,one_pow,
          one_smul]
      rw [ite_eq_right t,u.inner_eq_zero t,zero_smul,smul_zero]
    rw [offImage _ y,Complex.ofReal_zero,zero_smul]
    refine hasSum_zero.congr_fun fun i => ?_
    have t : j i ≠ x := fun e => y ⟨i,e⟩
    rw [← z i,b.orthonormal.inner_eq_zero t,zero_smul,smul_zero]
  refine ⟨⟨S,b,v,fun i => (h₁ i).1,summable h₂,h₃,c,s⟩,⟨fun i => (h₁ i).2,h₂⟩,?_⟩
  intro f f₀
  change (∑' i, f (v i)) = _
  have y : Function.support (fun x => f (v x)) ⊆ range j := by
    intro x tx
    by_contra g
    exact tx ((congrArg f (offImage _ g)).trans f₀)
  rw [← q.tsum_eq y]
  exact tsum_congr fun i => by rw [onImage]

end Continuum.AmbientTrace
