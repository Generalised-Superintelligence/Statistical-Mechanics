module

public import Lattice.WarmLinkAlgebra
public import Lattice.LayerSlopeStrong

/-! Strong convergence of the fixed-difference polynomial trace tests. -/

@[expose] public section
noncomputable section
open Filter Topology Polynomial ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace BigOperators Polynomial
open Continuum.TraceWeight (Represents)
open Continuum.RankBound (Cost)
open Lattice.WarmTrace
namespace Lattice.WarmLink

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem mul_contract {A B : Op H} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖A*B‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  simpa only [one_mul] using mul_le_mul hA hB (norm_nonneg _) zero_le_one

omit [CompleteSpace H] in
theorem pow_contract (A : Op H) (hA : ‖A‖ ≤ 1) (n : ℕ) : ‖A^n‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ‖ContinuousLinearMap.id ℂ H‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ]
    exact mul_contract ih hA

omit [CompleteSpace H] in
theorem test_contract {A B P : Op H} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (k j : ℕ) : ‖test A B P k j‖ ≤ 1 :=
  mul_contract (mul_contract hP (pow_contract B hB _)) (mul_contract (pow_contract A hA _) hP)

omit [CompleteSpace H] in
theorem strong_mul {α : Type*} {l : Filter α} {A B : α → Op H} {A₀ B₀ : Op H}
    (hA : ∀ n, ‖A n‖ ≤ 1)
    (a : ∀ x, Tendsto (fun n => A n x) l (𝓝 (A₀ x)))
    (b : ∀ x, Tendsto (fun n => B n x) l (𝓝 (B₀ x))) (x : H) :
    Tendsto (fun n => (A n*B n) x) l (𝓝 ((A₀*B₀) x)) := by
  change Tendsto (fun n => A n (B n x)) l (𝓝 (A₀ (B₀ x)))
  exact LayerSlope.apply_strong_limit (b x) a hA

omit [CompleteSpace H] in
theorem test_strong {α : Type*} {l : Filter α} {A B P : α → Op H} {A₀ B₀ P₀ : Op H}
    (hA : ∀ n, ‖A n‖ ≤ 1) (hB : ∀ n, ‖B n‖ ≤ 1) (hP : ∀ n, ‖P n‖ ≤ 1)
    (a : ∀ x, Tendsto (fun n => A n x) l (𝓝 (A₀ x)))
    (b : ∀ x, Tendsto (fun n => B n x) l (𝓝 (B₀ x)))
    (p : ∀ x, Tendsto (fun n => P n x) l (𝓝 (P₀ x))) (k j : ℕ) (x : H) :
    Tendsto (fun n => test (A n) (B n) (P n) k j x) l (𝓝 (test A₀ B₀ P₀ k j x)) := by
  exact strong_mul (fun n => mul_contract (hP n) (pow_contract (B n) (hB n) _))
    (strong_mul hP p (LayerSlope.strong_pow_limit b hB _))
    (strong_mul (fun n => pow_contract (A n) (hA n) _) (LayerSlope.strong_pow_limit a hA _) p) x

/-- A fixed trace-class difference, projected by strongly converging
contractive projections, controls the polynomial trace limits. -/
theorem polynomial_tendsto_of_strong {α : Type*} {l : Filter α}
    {A B : Op H} {An Bn Pn : α → Op H} {M : ℝ}
    (hD : Cost (A-B) 1 M)
    (diff : ∀ n, An n-Bn n = Pn n*(A-B)*Pn n)
    (hA : ∀ n, ‖An n‖ ≤ 1) (hB : ∀ n, ‖Bn n‖ ≤ 1) (hP : ∀ n, ‖Pn n‖ ≤ 1)
    (a : ∀ x, Tendsto (fun n => An n x) l (𝓝 (A x)))
    (b : ∀ x, Tendsto (fun n => Bn n x) l (𝓝 (B x)))
    (p : ∀ x, Tendsto (fun n => Pn n x) l (𝓝 ((1:Op H) x)))
    (q : ℝ[X]) {F : Weight H} {Fn : α → Weight H}
    (hF : Represents (Polynomial.aeval A q-Polynomial.aeval B q) F)
    (hFn : ∀ n, Represents (Polynomial.aeval (An n) q-Polynomial.aeval (Bn n) q) (Fn n)) :
    Tendsto (fun n => Fn n 1) l (𝓝 (F 1)) := by
  obtain ⟨G,hG,_⟩ := weight_of_cost hD
  have v := polynomial_value hG (P := (1:Op H)) (by simp only [one_mul,mul_one]) q hF
  have vn (n : α) := polynomial_value hG (diff n) q (hFn n)
  rw [v]
  simp only [vn]
  apply tendsto_finsetSum
  intro k _
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro j _
  exact strong_continuity hD hG (fun n => test_contract (hA n) (hB n) (hP n) k j)
    (test_strong hA hB hP a b p k j)

#print axioms polynomial_tendsto_of_strong

end Lattice.WarmLink
