module

public import Lattice.SiteTilt

/-!
# Reflected Poisson atoms from the lower-half-strip scalar response
-/

@[expose] public section
noncomputable section
open Set UnitAddTorus Matrix
open scoped Classical ComplexOrder MatrixOrder
open Lattice.Crystal Lattice.Symbol
namespace Lattice.SiteTilt

theorem scalar_reflection {z : ℂ} (p : |z.im| < Real.pi) {x : ℝ}
    (h : x ∈ Icc (0:ℝ) 1) :
    scalar (-z) x = 1-scalar z (1-x) := by
  have p' : |(-z).im| < Real.pi := by simpa only [Complex.neg_im,abs_neg] using p
  have h' : 1-x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h.2,sub_le_self 1 h.1⟩
  have n := denominator p' h
  have m := denominator p h'
  rw [Complex.exp_neg] at n
  rw [Complex.ofReal_sub,Complex.ofReal_one] at m
  unfold scalar
  rw [Complex.exp_neg,Complex.ofReal_sub,Complex.ofReal_one]
  field_simp [Complex.exp_ne_zero z,n,m]
  ring_nf
  have k : (↑x : ℂ) - ↑x * Complex.exp z + Complex.exp z ≠ 0 := by
    intro e
    apply m
    linear_combination e
  apply mul_right_cancel₀ k
  simp only [add_mul,sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ k,mul_one]
  ring

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem reflected (ha : Occupation a) (S : Finset (d → ℤ)) {y : ℝ} (p : 0 < y) (u : ℝ) :
    (Matrix.trace ((M (compression (coeff a) S) (-field y u))⁻¹ *
      D (compression (coeff a) S) (-field y u))).im =
      -SiteTrace.trace ha (fun x => PoissonTest.atom y u (1-x)) S := by
  have e := angle p u
  have q : |(field y u).im| < Real.pi := by rw [abs_of_pos e.1]; exact e.2
  have r : |(-field y u).im| < Real.pi := by simpa only [Complex.neg_im,abs_neg] using q
  rw [trace_scalar (Gram.positive ha S).isHermitian r (SiteTrace.eigenvalue_mem ha S),
    Complex.im_sum,SiteTrace.trace,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [scalar_reflection q (SiteTrace.eigenvalue_mem ha S i),
    Complex.sub_im,Complex.one_im,zero_sub,scalar_atom p u]

end Lattice.SiteTilt
