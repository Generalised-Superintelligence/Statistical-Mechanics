module

public import Continuum.PositiveTrace

/-!
# Testing a positive summable spectrum against bounded operators
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
namespace Continuum.TraceWeight

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {F G : (H →L[ℂ] H) →L[ℂ] ℂ}

def term (s : Spectrum A) (i : s.I) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (s.level i : ℂ) • ((innerSL ℂ (s.basis i)).comp (ContinuousLinearMap.apply ℂ H (s.basis i)))

def pair (s : Spectrum A) := ∑' i, term s i

omit [CompleteSpace H] in
theorem bound (s : Spectrum A) (i : s.I) : ‖term s i‖ ≤ s.level i := by
  refine opNorm_le_bound _ (s.positive i) fun T => ?_
  simp only [term,smul_apply,comp_apply,apply_apply,innerSL_apply_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (s.positive i)]
  apply mul_le_mul_of_nonneg_left _ (s.positive i)
  refine (norm_inner_le_norm _ _).trans ?_
  simpa only [s.basis.orthonormal.norm_eq_one,one_mul,mul_one] using
    T.le_opNorm (s.basis i)

omit [CompleteSpace H] in
theorem converges (s : Spectrum A) : HasSum (term s) (pair s) :=
  (Summable.of_norm_bounded (f := term s) s.finite (bound s)).hasSum

omit [CompleteSpace H] in
theorem value (s : Spectrum A) (T : H →L[ℂ] H) :
    HasSum (fun i => (s.level i : ℂ) * ⟪s.basis i,T (s.basis i)⟫_ℂ) (pair s T) :=
  (converges s).mapL (ContinuousLinearMap.apply ℂ ℂ T)

/-- A trace weight is specified by every diagonal of every two-sided product.
This formulation is stable under linear combinations, even for indefinite operators. -/
def Represents (A : H →L[ℂ] H) (F : (H →L[ℂ] H) →L[ℂ] ℂ) : Prop :=
  ∀ {I : Type u} (b : HilbertBasis I ℂ H) (L R : H →L[ℂ] H),
    HasSum (fun j => ⟪b j,L (A (R (b j)))⟫_ℂ) (F (R * L))

theorem unique (h : Represents A F) (g : Represents A G) : F = G := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ H
  ext T
  simpa only [mul_one] using (h b 1 T).unique (g b 1 T)

theorem cyclic (h : Represents A F) (g : Represents B G) (L R : H →L[ℂ] H) :
    F (L * B * R) = G (R * A * L) := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ H
  exact (h b R (L * B)).unique (g b (R * A * L) 1 |>.congr_fun fun i => by rfl) |>.trans
    (by rw [one_mul])

omit [CompleteSpace H] in
theorem add (h : Represents A F) (g : Represents B G) : Represents (A+B) (F+G) := by
  intro I b L R
  exact ((h b L R).add (g b L R)).congr_fun fun j => by
    rw [add_apply,map_add,inner_add_right]

omit [CompleteSpace H] in
theorem smul (h : Represents A F) (z : ℝ) : Represents (z • A) (z • F) := by
  intro I b L R
  refine ((h b L R).const_smul z).congr_fun fun j => ?_
  rw [smul_apply,← Complex.coe_smul,map_smul,inner_smul_right,← Complex.coe_smul,smul_eq_mul]

end Continuum.TraceWeight
