module

public import Continuum.HilbertRows
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Hilbert–Schmidt estimates by testing finite orthonormal families
-/

@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace
namespace Lattice.HilbertToll

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →L[ℂ] H} {a b c : ℝ} {ι : Type v} [Fintype ι]

abbrev Batch (ι H : Type v) [Fintype ι] [NormedAddCommGroup H] := PiLp 2 (fun _ : ι => H)

def batch (A : H →L[ℂ] H) (x : ι → H) : Batch ι H := WithLp.toLp 2 (fun i => A (x i))

/-- Testing finite families avoids differentiation in the ideal norm. -/
def Bound (A : H →L[ℂ] H) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ {ι : Type v} [Fintype ι] (x : ι → H), Orthonormal ℂ x → ‖batch A x‖ ≤ a

section
omit [CompleteSpace H]

theorem squared (A : H →L[ℂ] H) (x : ι → H) :
    ‖batch A x‖^2 = ∑ i, ‖A (x i)‖^2 := PiLp.norm_sq_eq_of_L2 _ _

theorem mono (h : Bound A a) (u : a ≤ b) : Bound A b :=
  ⟨h.1.trans u,fun x t => (h.2 x t).trans u⟩

theorem test (h : Bound A a) {x : ι → H} (hx : Orthonormal ℂ x) :
    ∑ i, ‖A (x i)‖^2 ≤ a^2 := by
  rw [← squared]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.2 x hx) _

theorem of_test (ha : 0 ≤ a)
    (h : ∀ {ι : Type v} [Fintype ι] (x : ι → H), Orthonormal ℂ x → ∑ i, ‖A (x i)‖^2 ≤ a^2) :
    Bound A a := by
  refine ⟨ha,fun x hx => le_of_sq_le_sq ?_ ha⟩
  rw [squared]
  exact h x hx

theorem zero (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Bound (0 : H →L[ℂ] H) 0 := by
  apply of_test le_rfl
  intros
  simp

theorem add (h : Bound A a) (k : Bound B b) : Bound (A+B) (a+b) := by
  refine ⟨add_nonneg h.1 k.1,fun x hx => ?_⟩
  exact (norm_add_le (batch A x) (batch B x)).trans (add_le_add (h.2 x hx) (k.2 x hx))

theorem sub (h : Bound A a) (k : Bound B b) : Bound (A-B) (a+b) := by
  refine ⟨add_nonneg h.1 k.1,fun x hx => ?_⟩
  exact (norm_sub_le (batch A x) (batch B x)).trans (add_le_add (h.2 x hx) (k.2 x hx))

theorem neg (h : Bound A a) : Bound (-A) a := by
  refine ⟨h.1,fun x hx => ?_⟩
  exact (norm_neg (batch A x)).le.trans (h.2 x hx)

theorem scale (h : Bound A a) (s : ℝ) : Bound (s • A) (|s| * a) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.1,fun x hx => ?_⟩
  change ‖s • batch A x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.2 x hx) (abs_nonneg _)

theorem batch_mul (A B : H →L[ℂ] H) (x : ι → H) :
    ‖batch (B*A) x‖ ≤ ‖B‖*‖batch A x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [squared,mul_pow,squared,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) _

theorem left (h : Bound A a) (g : ‖B‖ ≤ b) : Bound (B*A) (b*a) :=
  ⟨mul_nonneg ((norm_nonneg _).trans g) h.1,fun x hx =>
    (batch_mul A B x).trans (mul_le_mul g (h.2 x hx) (norm_nonneg _) ((norm_nonneg _).trans g))⟩

end

theorem of_dual (h : 0 ≤ a) {J : Type v} (e : HilbertBasis J ℂ H)
    (u : ∀ F : Finset J, ∑ j ∈ F, ‖A (e j)‖^2 ≤ a^2) : Bound (adjoint A) a := by
  apply of_test h
  intro ι _ x hx
  have s := hasSum_sum (s:=Finset.univ) fun i _ =>
    Continuum.HilbertRows.parseval e (adjoint A (x i))
  apply le_of_tendsto s
  filter_upwards with F
  refine le_trans ?_ (u F)
  apply Finset.sum_le_sum
  intro j _
  simp only [adjoint_inner_left]
  exact hx.sum_inner_products_le _

theorem dual (h : Bound A a) : Bound (adjoint A) a := by
  obtain ⟨J,e,_⟩ := exists_hilbertBasis ℂ H
  refine of_dual h.1 e fun F => ?_
  rw [← Finset.sum_coe_sort]
  exact test h (e.orthonormal.comp (fun j : F => j.1) Subtype.val_injective)

theorem right (h : Bound A a) (g : ‖B‖ ≤ b) : Bound (A*B) (b*a) := by
  have v : ‖adjoint B‖ ≤ b := by rwa [adjoint.norm_map]
  have w := dual (left (dual h) v)
  rwa [ContinuousLinearMap.mul_def,adjoint_comp,adjoint_adjoint,adjoint_adjoint] at w

#print axioms right

end Lattice.HilbertToll
