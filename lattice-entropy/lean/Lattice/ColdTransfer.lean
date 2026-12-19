module

public import Lattice.ColdTransferMean

/-!
# Simultaneous polynomial approximation of Rényi response and mean

The exponent depends only on the entropy order. For every desired
error a single polynomial controls all spectral trace differences
through the rank cost and also approximates the integrated scalar
variance coefficient.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open Continuum
open Continuum.ResolventWeight (weight)
open scoped Classical
namespace Lattice.ColdTransfer

universe u

theorem simultaneous {α : ℝ} (hα : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ P : Polynomial ℝ,
      P.eval 0 = 0 ∧ P.eval 1 = 0 ∧
      |(∫ t in Ioo (0:ℝ) 1, P.eval t/(t*(1-t))) - TraceExcess.weight α| ≤ ε ∧
      (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A B : H →L[ℂ] H} {F G : (ℝ → ℝ) → ℝ} {M : ℝ},
        CutTrace.Represents A F → CutTrace.Represents B G → RankBound.Cost (A-B) q M →
        |(F (Renyi.entropy α)-G (Renyi.entropy α)) - (F P.eval-G P.eval)| ≤ ε*M) := by
  obtain ⟨v,hv,C,hC,hD⟩ := entropy_derivative_bound hα
  let r := v/2
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨half_pos hv.1,by unfold r; linarith [hv.2]⟩
  have hrv : r < v := by unfold r; linarith [hv.1]
  refine ⟨r/2,⟨half_pos hr.1,by linarith [hr.2]⟩,fun ε hε => ?_⟩
  let T := 2*massConstant r
  let S := (2+(r/2)⁻¹)*massConstant r
  let K := 1+T+S
  have hm := massConstant_nonneg r
  have hT : 0 ≤ T := by unfold T; positivity
  have hS : 0 ≤ S := by unfold S; have h := hr.1; positivity
  have hK : 0 < K := by unfold K; linarith
  let η := ε/K
  have hη : 0 < η := div_pos hε hK
  have he : η*K = ε := div_mul_cancel₀ _ hK.ne'
  obtain ⟨P,h₀,h₁,hP⟩ := normalized_polynomial hα hv hr hrv hC hη hD
  refine ⟨P,h₀,h₁,?_,?_⟩
  · refine (scalar_cost hα hr hη.le P h₀ h₁ hP).trans ?_
    change η*S ≤ ε
    exact (mul_le_mul_of_nonneg_left (show S ≤ K by unfold K; linarith) hη.le).trans_eq he
  intro H _ _ _ A B F G M hF hG hc
  have hM := RankBound.nonneg hc
  refine (rank_cost hα hr hη.le P h₀ hP hF hG hc).trans ?_
  have h' : η*T ≤ ε :=
    (mul_le_mul_of_nonneg_left (show T ≤ K by unfold K; linarith) hη.le).trans_eq he
  calc
    η*(2*M*massConstant r) = η*T*M := by unfold T; ring
    _ ≤ ε*M := mul_le_mul_of_nonneg_right h' hM

end Lattice.ColdTransfer
