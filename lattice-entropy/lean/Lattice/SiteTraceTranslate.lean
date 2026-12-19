module

public import Lattice.SiteTraceMatrix

/-!
# Translation invariance of the spectral trace

Translation reindexes the finite compression without changing its
entries. Equality of characteristic polynomials preserves the whole
multiset of eigenvalues, including multiplicities. Thus translation
invariance holds for every scalar trace test.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set UnitAddTorus Matrix
open scoped Classical ComplexOrder MatrixOrder ComplexConjugate
open Lattice.Crystal Lattice.Symbol
namespace Lattice.SiteTrace

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def translationEquiv (S : Finset (d → ℤ)) (h : d → ℤ) :
    S ≃ S.image (fun x => x+h) :=
  Equiv.ofBijective (fun x => ⟨x.1+h,Finset.mem_image.mpr ⟨x.1,x.2,rfl⟩⟩)
    ⟨fun x y e => Subtype.ext (add_right_cancel (congrArg Subtype.val e)),
      fun y => by
        obtain ⟨x,k,e⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨x,k⟩,Subtype.ext e⟩⟩

theorem translationEquiv_apply (S : Finset (d → ℤ)) (h : d → ℤ) (x : S) :
    (translationEquiv S h x).1 = x.1+h := rfl

theorem translationEquiv_symm (S : Finset (d → ℤ)) (h : d → ℤ)
    (x : S.image (fun y => y+h)) :
    ((translationEquiv S h).symm x).1+h = x.1 := by
  rw [← translationEquiv_apply,Equiv.apply_symm_apply]

theorem compression_translate (p : (d → ℤ) → ℂ)
    (S : Finset (d → ℤ)) (h : d → ℤ) :
    Matrix.reindex (translationEquiv S h) (translationEquiv S h) (compression p S) =
      compression p (S.image (fun x => x+h)) := by
  ext i j
  rw [Matrix.reindex_apply]
  change p (((translationEquiv S h).symm j).1-((translationEquiv S h).symm i).1) =
    p (j.1-i.1)
  conv_rhs => rw [← translationEquiv_symm S h j,← translationEquiv_symm S h i,
    add_sub_add_right_eq_sub]

theorem trace_roots (ha : Occupation a) (f : ℝ → ℝ) (S : Finset (d → ℤ)) :
    trace ha f S = ((compression (coeff a) S).charpoly.roots.map (fun z : ℂ => f z.re)).sum := by
  unfold trace
  rw [(Gram.positive ha S).isHermitian.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  simp [Function.comp_def]
  rfl

theorem trace_translate (ha : Occupation a) (f : ℝ → ℝ)
    (S : Finset (d → ℤ)) (h : d → ℤ) :
    trace ha f (S.image (fun x => x+h)) = trace ha f S := by
  rw [trace_roots,trace_roots,← compression_translate,Matrix.charpoly_reindex]

theorem excess_translate (ha : Occupation a) (f : ℝ → ℝ)
    (S : Finset (d → ℤ)) (h : d → ℤ) :
    excess ha f (S.image (fun x => x+h)) = excess ha f S := by
  rw [excess,trace_translate,Finset.card_image_of_injective S
    (fun _ _ e => add_right_cancel e),excess]

#print axioms trace_translate
#print axioms excess_translate

end Lattice.SiteTrace
