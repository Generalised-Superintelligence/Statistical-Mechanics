module

public import Dipolar.FieldClassification

/-!
# A four-factor test without the diagonal averaging step

The field proof bounds a product of two node polynomials times a
diagonal Fourier sum. That sum has extra zeros. For local rigidity we
return to the estimate before averaging and choose a strictly positive
constant for the multiplier. It may depend on the two widths.
-/

@[expose] public section
noncomputable section
open Real Set Dipolar.Diagonal Dipolar.HermiteEdge Dipolar.TriangleSymbol
open Dipolar.FieldAmplitude Dipolar.NodeComparison Dipolar.TriangleLift
open Dipolar.SecondPolynomial (X)
open Dipolar.Torus (Space)

namespace Dipolar.NodePenalty

def Paid (h : ℕ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y, c*(nodes h x * nodes h y) ≤ Z h (split h) x y

def factor (h : ℕ) := 1 / (4 + 4 * mid h ^ 2)

theorem window (h : ℕ) (x y : ℝ) : Window h x y (factor h) := by
  refine ⟨by unfold factor; positivity,?_,?_⟩
  · rw [factor,div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (mid h)]
  intro _
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold scaled
  have r (z : ℝ) := mul_le_mul_of_nonneg_left (SecondPolynomial.range z).2 (sq_nonneg (mid h))
  linarith only [r x,r y,sq_nonneg (mid h)]

variable {h f : ℕ}

theorem large (w : 10 ≤ h) : Paid h := by
  have c := FieldClassification.strong w
  have m := FieldTests.positive h
  refine ⟨factor h / (1600*mid h),by unfold factor; positivity,?_⟩
  intro x y
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (1600 * mid h)]
  have e (t : ℝ) : X t = X (arccos (cos t)) := by
    rw [X,X,cos_arccos (neg_one_le_cos t) (cos_le_one t)]
  have l (t : ℝ) : nodes h t = nodes h (arccos (cos t)) := by
    simp only [nodes,CornerChart.same (e t)]
  have i (t : ℝ) : arccos (cos t) ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  rw [canonical (e x) (e y),l x,l y]
  rcases le_total (arccos (cos y)) (arccos (cos x)) with p|p
  · exact FieldAssembly.ordered w c (i x) (i y) p (window _ _ _)
  · rw [TriangleSymbol.symmetric,mul_comm (nodes h _)]
    exact FieldAssembly.ordered w c (i y) (i x) p (window _ _ _)

theorem small (a : CornerCore.Complete h f) (p : 0 < f) : Paid h := by
  refine ⟨(f:ℝ)/EdgeIntervals.unit,by unfold EdgeIntervals.unit; positivity,?_⟩
  intro x y
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num [EdgeIntervals.unit]),mul_comm _ (EdgeIntervals.unit:ℝ)]
  exact le_trans (le_add_of_nonneg_left (mul_nonneg (by norm_num)
    (mul_nonneg (SecondPolynomial.range x).1 (SecondPolynomial.range y).1))) (a x y)

theorem all (w : 2 ≤ h) : Paid h := by
  rcases le_or_gt 10 h with e|e
  · exact large e
  interval_cases h
  · refine ⟨1/6250,by norm_num,fun x y => ?_⟩
    rw [SecondPolynomial.node,SecondPolynomial.node,div_mul_eq_mul_div,one_mul]
    exact (SecondSquare.full x y).2
  · exact small FiniteCorners.square3 (by decide)
  · exact small FiniteCorners.square4 (by decide)
  · exact small FiniteCorners.square5 (by decide)
  · exact small FiniteCorners.square6 (by decide)
  · exact small FiniteCorners.square7 (by decide)
  · exact small FiniteCorners.square8 (by decide)
  · exact small FiniteCorners.square9 (by decide)

theorem formula {x y : ℝ} {k : Space} (h : ℕ) (a : Angles x y k) :
    IntegerFilter.weight (filters h) k = nodes h x * nodes h y := by
  unfold Angles at a
  simp only [nodes,filters,IntegerFilter.weight,EdgeSeries.cosine,a,
    Int.cast_zero,Int.cast_natCast,Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_one,
    zero_mul,add_zero,zero_add]
  ring

end Dipolar.NodePenalty
