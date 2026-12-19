module

public import Lattice.Gram
public import Lattice.Surface
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Spectral trace of a finite lattice occupation compression

The compression is a positive contraction. The trace is defined by
the finite list of its eigenvalues and the excess subtracts the
corresponding bulk integral.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set UnitAddTorus Matrix
open scoped Classical ComplexOrder MatrixOrder ComplexConjugate
open Lattice.Crystal Lattice.Symbol
namespace Lattice.SiteTrace

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def trace (ha : Occupation a) (f : ℝ → ℝ) (S : Finset (d → ℤ)) : ℝ :=
  ∑ i : S, f ((Gram.positive ha S).isHermitian.eigenvalues i)

def excess (ha : Occupation a) (f : ℝ → ℝ) (S : Finset (d → ℤ)) : ℝ :=
  trace ha f S - S.card * ∫ x, f (a x)

theorem eigenvalue_mem (ha : Occupation a) (S : Finset (d → ℤ)) (i : S) :
    (Gram.positive ha S).isHermitian.eigenvalues i ∈ Icc (0:ℝ) 1 := by
  refine ⟨(Gram.positive ha S).eigenvalues_nonneg i,?_⟩
  let A := compression (coeff a) S
  let hA : A.IsHermitian := (Gram.positive ha S).isHermitian
  let v := hA.eigenvectorBasis i
  have h : (1-A).PosSemidef := Matrix.le_iff.mp (Gram.contraction ha S).2
  have g := h.re_dotProduct_nonneg (⇑v)
  have j : (RCLike.re (dotProduct (star (⇑v)) (⇑v)) : ℝ) = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K]
    change (RCLike.re (↑‖v‖ ^ 2 : ℂ) : ℝ) = 1
    rw [hA.eigenvectorBasis.orthonormal.1 i]
    norm_num
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,map_sub,j,
    ← hA.eigenvalues_eq i] at g
  exact sub_nonneg.mp g

@[simp] theorem trace_empty (ha : Occupation a) (f : ℝ → ℝ) :
    trace ha f ∅ = 0 := by
  simp [trace]

@[simp] theorem excess_empty (ha : Occupation a) (f : ℝ → ℝ) :
    excess ha f ∅ = 0 := by
  simp [excess]

@[simp] theorem trace_zero (ha : Occupation a) (S : Finset (d → ℤ)) :
    trace ha (fun _ => 0) S = 0 := by simp [trace]

theorem trace_add (ha : Occupation a) (f g : ℝ → ℝ) (S : Finset (d → ℤ)) :
    trace ha (fun t => f t + g t) S = trace ha f S + trace ha g S := by
  simp [trace,Finset.sum_add_distrib]

theorem trace_sub (ha : Occupation a) (f g : ℝ → ℝ) (S : Finset (d → ℤ)) :
    trace ha (fun t => f t - g t) S = trace ha f S - trace ha g S := by
  simp [trace,Finset.sum_sub_distrib]

theorem trace_smul (ha : Occupation a) (c : ℝ) (f : ℝ → ℝ) (S : Finset (d → ℤ)) :
    trace ha (fun t => c*f t) S = c * trace ha f S := by
  simp [trace,Finset.mul_sum]

theorem trace_const (ha : Occupation a) (c : ℝ) (S : Finset (d → ℤ)) :
    trace ha (fun _ => c) S = S.card * c := by
  simp [trace, nsmul_eq_mul]

theorem trace_congr (ha : Occupation a) (f g : ℝ → ℝ) (S : Finset (d → ℤ))
    (h : EqOn f g (Icc 0 1)) : trace ha f S = trace ha g S := by
  exact Finset.sum_congr rfl (fun i _ => h (eigenvalue_mem ha S i))

theorem trace_mono (ha : Occupation a) (f g : ℝ → ℝ) (S : Finset (d → ℤ))
    (h : ∀ t ∈ Icc 0 1, f t ≤ g t) : trace ha f S ≤ trace ha g S :=
  Finset.sum_le_sum (fun i _ => h _ (eigenvalue_mem ha S i))

theorem excess_add (ha : Occupation a) (f g : ℝ → ℝ) (S : Finset (d → ℤ))
    (h : Integrable (fun x => f (a x))) (k : Integrable (fun x => g (a x))) :
    excess ha (fun t => f t+g t) S = excess ha f S + excess ha g S := by
  rw [excess,trace_add,integral_add h k]
  unfold excess
  ring

theorem excess_sub (ha : Occupation a) (f g : ℝ → ℝ) (S : Finset (d → ℤ))
    (h : Integrable (fun x => f (a x))) (k : Integrable (fun x => g (a x))) :
    excess ha (fun t => f t-g t) S = excess ha f S - excess ha g S := by
  rw [excess,trace_sub,integral_sub h k]
  unfold excess
  ring

theorem excess_smul (ha : Occupation a) (c : ℝ) (f : ℝ → ℝ) (S : Finset (d → ℤ)) :
    excess ha (fun t => c*f t) S = c*excess ha f S := by
  rw [excess,trace_smul,integral_const_mul]
  unfold excess
  ring

end Lattice.SiteTrace
