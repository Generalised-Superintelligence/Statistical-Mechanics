module

public import Continuum.FiniteTail

/-!
# Counting singular values by projection

If A is small on the orthogonal complement of V, projection onto V
is injective on every span of right singular vectors above that
threshold. This counts eigenvalues with multiplicity, including ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap Module.End Submodule
open Continuum.FiniteTail
namespace Continuum.SpectralCount

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Type v} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {A : H →L[ℂ] G} {N d : ℕ} {ε : ℝ}
variable [CompleteSpace H] [CompleteSpace G]
variable {ι : Type*} {b : ι → H} {e : ι → ℝ}

omit [CompleteSpace H] in
theorem form [Fintype ι] (h : Orthonormal ℂ b) (c : ι → ℂ) (w : ι → ℝ) :
    (⟪∑ i, c i • b i, ∑ i, (c i * ↑(w i)) • b i⟫_ℂ).re =
      ∑ i, ‖c i‖^2 * w i := by
  rw [h.inner_sum c (fun i => c i * ↑(w i)),Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,RCLike.conj_mul,← RCLike.ofReal_pow]
  change (Complex.ofReal (‖c i‖^2) * (w i:ℂ)).re = _
  rw [← Complex.ofReal_mul,Complex.ofReal_re]

omit [CompleteSpace H] in
theorem norm [Fintype ι] (h : Orthonormal ℂ b) (c : ι → ℂ) :
    ‖∑ i, c i • b i‖^2 = ∑ i, ‖c i‖^2 := by
  have w := form h c (fun _ => 1)
  simp only [Complex.ofReal_one,mul_one] at w
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans w

theorem energy [Fintype ι] (h : Orthonormal ℂ b) (c : ι → ℂ)
    (w : ∀ i, adjoint A (A (b i)) = (e i:ℂ) • b i) :
    ‖A (∑ i, c i • b i)‖^2 = ∑ i, ‖c i‖^2 * e i := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← adjoint_inner_right]
  have t : adjoint A (A (∑ i, c i • b i)) = ∑ i, (c i * ↑(e i)) • b i := by
    simp only [map_sum,map_smul,w,smul_smul]
  rw [t]
  exact form h c e

theorem dimension [Fintype ι] (h : Orthonormal ℂ b)
    (w : ∀ i, adjoint A (A (b i)) = (e i:ℂ) • b i)
    (p : Estimate A N ε) (z : ∀ i, ε^2 < e i) : Fintype.card ι ≤ N := by
  obtain ⟨V,j,m,r⟩ := p
  let v (i : ι) := V.orthogonalProjectionOnto (b i)
  suffices l : LinearIndependent ℂ v from l.fintype_card_le_finrank.trans m
  rw [Fintype.linearIndependent_iff]
  intro c u i
  have t : (∑ i, c i • b i) ∈ Vᗮ := by
    rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff,map_sum]
    simpa only [map_smul] using u
  have a := pow_le_pow_left₀ (norm_nonneg _) (r _ t) 2
  rw [energy h c w,mul_pow,norm h c,mul_comm,Finset.sum_mul] at a
  by_contra k
  exact (not_lt_of_ge a) (Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (z i).le (sq_nonneg _))
    ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left (z i) (sq_pos_of_pos (norm_pos_iff.mpr k))⟩)

theorem count (h : Orthonormal ℂ b)
    (w : ∀ i, adjoint A (A (b i)) = (e i:ℂ) • b i)
    (p : Estimate A N ε) (s : Finset ι) (z : ∀ i ∈ s, ε^2 < e i) :
    s.card ≤ N := by
  rw [← Fintype.card_coe]
  exact dimension (e := fun i : s => e i) (h.comp Subtype.val Subtype.val_injective)
    (fun i => w i) p (fun i => z i i.2)

end Continuum.SpectralCount
