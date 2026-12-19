module

public import Continuum.LevelCount

/-!
# Interlacing for a form bound off a subspace of finite codimension
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
namespace Continuum.CountComparison

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {ι κ : Type*} {r : ℝ}

omit [CompleteSpace H] in
theorem lower (s : Spectrum A) [Fintype ι] (j : ι → s.I) (u : Function.Injective j)
    (h : ∀ i, r < s.level (j i)) (c : ι → ℂ) (i : ι) (v : c i ≠ 0) :
    r * ‖∑ k, c k • s.basis (j k)‖^2 < quad A (∑ k, c k • s.basis (j k)) := by
  have o := s.basis.orthonormal.comp j u
  have a : A (∑ k, c k • s.basis (j k)) =
      ∑ k, (c k * ↑(s.level (j k))) • s.basis (j k) := by
    simp only [map_sum,map_smul,s.eigen,smul_smul]
  rw [quad,a]
  have e := SpectralCount.form o c (s.level ∘ j)
  have n := SpectralCount.norm o c
  simp only [Function.comp_apply] at e n
  rw [n,e,mul_comm,Finset.sum_mul]
  exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (h k).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (h i) (sq_pos_of_pos (norm_pos_iff.mpr v))⟩

theorem upper (s : Spectrum A) (p : 0 < r) {x : H}
    (v : ∀ i ∈ above s.finite p, ⟪s.basis i,x⟫_ℂ = 0) : quad A x ≤ r * ‖x‖^2 := by
  have b := (HilbertRows.parseval s.basis x).mul_left r
  have t := s.form x
  rw [← t.tsum_eq,← b.tsum_eq]
  apply t.summable.tsum_le_tsum _ b.summable
  intro i
  rw [norm_inner_symm (s.basis i) x]
  by_cases k : r < s.level i
  · rw [norm_inner_symm x (s.basis i),v _ ((LevelCount.mem i).mpr k)]
    simp
  exact mul_le_mul_of_nonneg_right (le_of_not_gt k) (sq_nonneg _)

theorem interlace (s : Spectrum A) (t : Spectrum B) [Fintype κ] (v : κ → H)
    (h : ∀ x, (∀ i, ⟪v i,x⟫_ℂ = 0) → quad A x ≤ quad B x) (r : ℝ) :
    count s.level r ≤ count t.level r + Fintype.card κ := by
  rcases le_or_gt r 0 with p|p
  · simp only [LevelCount.zero _ p,zero_add]
    positivity
  let I := above s.finite p
  let J := above t.finite p
  let F : H →ₗ[ℂ] (J ⊕ κ → ℂ) :=
    LinearMap.pi fun i => (innerSL ℂ (Sum.elim (fun k : J => t.basis k) v i)).toLinearMap
  have l : LinearIndependent ℂ (fun i : I => F (s.basis i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c z i
    let x := ∑ k : I, c k • s.basis k
    have f : F x = 0 := by
      unfold x
      rw [map_sum]
      simpa only [map_smul] using z
    have a := h x (fun k => congrFun f (.inr k))
    have b := upper t p (x := x) (fun j e => congrFun f (.inl ⟨j,e⟩))
    by_contra k
    exact (a.trans b).not_gt (lower s (fun j : I => j.val) Subtype.val_injective
      (fun j => (LevelCount.mem _).mp j.property) c i k)
  have z := l.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe] at z
  rw [LevelCount.finite s.finite p,LevelCount.finite t.finite p]
  exact_mod_cast z

theorem mono (s : Spectrum A) (t : Spectrum B) (h : ∀ x, quad A x ≤ quad B x) (r : ℝ) :
    count s.level r ≤ count t.level r := by
  simpa using interlace s t (fun _ : Empty => (0:H)) (fun x _ => h x) r

end Continuum.CountComparison
