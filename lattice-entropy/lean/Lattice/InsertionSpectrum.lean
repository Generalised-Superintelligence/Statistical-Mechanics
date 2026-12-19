module

public import Lattice.InsertionSpectrumForm

/-!
# Interlacing for a principal submatrix

Map the eigenspace strictly above a threshold into the positive spectral
coordinates of the other matrix. In the reverse direction retain the
coordinates removed by the compression as well. Injectivity follows from
the opposite quadratic-form bounds.
-/

@[expose] public section
noncomputable section
open Matrix Set Function WithLp InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Classical
namespace Lattice.InsertionSpectrum

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : Matrix ι ι ℂ}

/-- Eigenvalue indices strictly above the threshold, including multiplicities. -/
def above (hA : A.IsHermitian) (t : ℝ) : Finset ι :=
  Finset.univ.filter fun i => t < hA.eigenvalues i

def count (hA : A.IsHermitian) (t : ℝ) : ℕ := (above hA t).card

theorem mem_above (hA : A.IsHermitian) (t : ℝ) (i : ι) :
    i ∈ above hA t ↔ t < hA.eigenvalues i := by simp [above]

/-- The strict count cannot increase upon compression to a principal submatrix. -/
theorem count_mono (hA : A.IsHermitian) (e : κ ↪ ι) (t : ℝ) :
    count (hA.submatrix e) t ≤ count hA t := by
  let hB := hA.submatrix e
  let I := above hB t
  let J := above hA t
  let F : EuclideanSpace ℂ κ →ₗ[ℂ] (J → ℂ) :=
    LinearMap.pi fun i : J =>
      (innerSL ℂ (hA.eigenvectorBasis i.val)).toLinearMap.comp (embed e)
  have l : LinearIndependent ℂ (fun i : I => F (hB.eigenvectorBasis i.val)) := by
    rw [Fintype.linearIndependent_iff]
    intro c z i
    let x : EuclideanSpace ℂ κ := ∑ k : I, c k • hB.eigenvectorBasis k.val
    have f : F x = 0 := by
      unfold x
      rw [map_sum]
      simpa only [map_smul] using z
    have hx : ∀ j, t < hA.eigenvalues j → ⟪hA.eigenvectorBasis j, embed e x⟫_ℂ = 0 :=
      fun j p => congrFun f (⟨j,(mem_above hA t j).mpr p⟩ : J)
    have b := nonpositive_upper hA t (embed e x) hx
    rw [form_embed,norm_embed] at b
    by_contra k
    have a := strict_lower hB (fun j : I => j.val) Subtype.val_injective
      (fun j => (mem_above hB t j.val).mp j.property) c i k
    exact a.not_ge b
  have h := l.fintype_card_le_finrank
  simp only [Module.finrank_pi,Fintype.card_coe] at h
  exact h

/-- Compressing a Hermitian matrix loses at most the number of coordinates
removed, at every strict spectral cutoff. -/
theorem count_upper (hA : A.IsHermitian) (e : κ ↪ ι) (t : ℝ) :
    count hA t ≤ count (hA.submatrix e) t + (Fintype.card ι - Fintype.card κ) := by
  let hB := hA.submatrix e
  let I := above hA t
  let J := above hB t
  let O := {i : ι // i ∉ Set.range e}
  let F : EuclideanSpace ℂ ι →ₗ[ℂ] (J ⊕ O → ℂ) :=
    LinearMap.pi (Sum.elim
      (fun j : J => (innerSL ℂ (hB.eigenvectorBasis j.val)).toLinearMap.comp (restrict e))
      (fun i : O => (LinearMap.proj i.val).comp (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap))
  have l : LinearIndependent ℂ (fun i : I => F (hA.eigenvectorBasis i.val)) := by
    rw [Fintype.linearIndependent_iff]
    intro c z i
    let x : EuclideanSpace ℂ ι := ∑ k : I, c k • hA.eigenvectorBasis k.val
    have f : F x = 0 := by
      unfold x
      rw [map_sum]
      simpa only [map_smul] using z
    have out : ∀ j, j ∉ Set.range e → x.ofLp j = 0 :=
      fun j p => congrFun f (.inr ⟨j,p⟩)
    have hx : ∀ j, t < hB.eigenvalues j → ⟪hB.eigenvectorBasis j,restrict e x⟫_ℂ = 0 :=
      fun j p => congrFun f (.inl ⟨j,(mem_above hB t j).mpr p⟩)
    have b := nonpositive_upper hB t (restrict e x) hx
    have q := form_embed e A (restrict e x)
    have n := norm_embed e (restrict e x)
    rw [recover e x out] at q n
    rw [← q,← n] at b
    by_contra k
    have a := strict_lower hA (fun j : I => j.val) Subtype.val_injective
      (fun j => (mem_above hA t j.val).mp j.property) c i k
    exact a.not_ge b
  have h := l.fintype_card_le_finrank
  simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_coe] at h
  have o : Fintype.card O = Fintype.card ι - Fintype.card κ := by
    dsimp [O]
    rw [Fintype.card_subtype_compl (fun i : ι => i ∈ Set.range e)]
    rw [← Fintype.card_congr (Equiv.ofInjective e e.injective)]
  rw [o] at h
  exact h

/-- Cauchy interlacing in the form of a spectral counting inequality for
deleting one coordinate. It is valid at every real threshold. -/
theorem interlace (hA : A.IsHermitian) (e : κ ↪ ι)
    (hsize : Fintype.card ι = Fintype.card κ + 1) (t : ℝ) :
    count (hA.submatrix e) t ≤ count hA t ∧
      count hA t ≤ count (hA.submatrix e) t + 1 := by
  refine ⟨count_mono hA e t,?_⟩
  have h := count_upper hA e t
  rw [hsize] at h
  omega

#print axioms count_mono
#print axioms count_upper
#print axioms interlace

end Lattice.InsertionSpectrum
