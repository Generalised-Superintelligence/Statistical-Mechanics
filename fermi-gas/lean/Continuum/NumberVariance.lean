module

public import Continuum.CountKernel
public import Continuum.PositiveLoss

/-!
# A logarithm and a constant for the number variance

The cut integral has an area expansion for every pair of open convex
bodies. The proof uses only the translation estimates on their Fourier
spectra. It also gives the exact spatial and momentum exchange identity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace Pointwise
open Set Continuum.Dilation Continuum.CountKernel Continuum.Cosine
open Continuum.DampedPair Continuum.SpectralBody Continuum.CosineLaw
namespace Continuum.NumberVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E} {R : ℝ}

theorem dual (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (r : ℝ) :
    pair μ ν r = pair ν μ r := by
  have hi : Integrable (Function.uncurry (fun x y : E => cost y (r • x))) (μ.prod ν) :=
    Cosine.bounded (by apply Continuous.measurable; unfold Function.uncurry cost; fun_prop) (fun p => amount ..)
  unfold pair deficit
  rw [integral_integral_swap hi]
  simp_rw [swap]

def normalized (D Γ : Set E) (R : ℝ) :=
  R / R ^ Module.finrank ℝ E * variance (R • D) Γ

variable (d : MeasurableSet D) (fin : volume D < ⊤)
  (m : MeasurableSet Γ) (b : volume Γ < ⊤)
include d fin m b

theorem identity (p : 0 < R) :
    variance (R • D) Γ = unitMass E * R ^ Module.finrank ℝ E * pair (angular Γ) (angular D) R⁻¹ := by
  have j : volume (R • D) < ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg _ p.le]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin
  let _ := spectral d fin
  rw [by_loss m b j (d.const_smul₀ R),scale,pair,
    formula m b (f := fun x => deficit (angular D) (R⁻¹ • x))
      ((Cosine.limit _).comp (continuous_const.smul continuous_id))]
  simp only [scaling volume p,deficit_eq d fin]
  simp_rw [mul_left_comm (weight Γ _) (R ^ Module.finrank ℝ E)]
  rw [integral_const_mul,mul_assoc]

theorem exchange (p : 0 < R) :
    variance (R • D) Γ = variance (R • Γ) D := by
  let _ := spectral d fin
  let _ := spectral m b
  rw [identity d fin m b p,identity m b d fin p,dual]

theorem formula_normalized (p : 0 < R) :
    normalized D Γ R = unitMass E * value (angular Γ) (angular D) R := by
  rw [normalized,identity d fin m b p,value]
  field_simp

theorem expansion (cd : Convex ℝ D) (od : IsOpen D) (nd : D.Nonempty)
    (cg : Convex ℝ Γ) (og : IsOpen Γ) (ng : Γ.Nonempty) :
    ∃ A B C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      |normalized D Γ R - (A*log R+B)| ≤ C / R^(1/3:ℝ) := by
  let _ := spectral d fin
  let _ := spectral m b
  obtain ⟨_,k⟩ := ConvexSpectrum.profile cd od fin nd
  obtain ⟨_,l⟩ := ConvexSpectrum.profile cg og b ng
  obtain ⟨A,B,C,q,h⟩ := CosineLaw.expansion l k
  have n : 0 < unitMass E := by unfold unitMass; positivity
  refine ⟨unitMass E*A,unitMass E*B,unitMass E*C,by positivity,fun R r => ?_⟩
  rw [formula_normalized d fin m b (zero_lt_one.trans_le r),mul_assoc,← mul_add,
    ← mul_sub,abs_mul,abs_of_pos n,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h R r) n.le

omit d m in
theorem convex (cd : Convex ℝ D) (od : IsOpen D) (nd : D.Nonempty)
    (cg : Convex ℝ Γ) (og : IsOpen Γ) (ng : Γ.Nonempty) (k : 0 < Module.finrank ℝ E) :
    ∃ A B C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      |variance (R • D) Γ / R ^ (Module.finrank ℝ E - 1) - (A*log R+B)| ≤
        C / R^(1/3:ℝ) := by
  obtain ⟨A,B,C,q,h⟩ := expansion od.measurableSet fin og.measurableSet b cd od nd cg og ng
  refine ⟨A,B,C,q,fun R p => ?_⟩
  have w := zero_lt_one.trans_le p
  have e : R ^ Module.finrank ℝ E = R^(Module.finrank ℝ E - 1) * R :=
    by rw [← pow_succ,Nat.sub_add_cancel k]
  rw [show variance (R • D) Γ / R ^ (Module.finrank ℝ E - 1) = normalized D Γ R by
    rw [normalized,e]; field_simp]
  exact h R p

omit d fin m b in
theorem bounded [Nontrivial E] (cd : Convex ℝ D) (od : IsOpen D)
    (bd : Bornology.IsBounded D) (nd : D.Nonempty)
    (cg : Convex ℝ Γ) (og : IsOpen Γ) (bg : Bornology.IsBounded Γ) (ng : Γ.Nonempty) :
    ∃ A B C : ℝ, 0 < A ∧ 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      |normalized D Γ R - (A*log R+B)| ≤ C / R^(1/3:ℝ) := by
  let _ := spectral od.measurableSet bd.measure_lt_top
  let _ := spectral og.measurableSet bg.measure_lt_top
  obtain ⟨_,k⟩ := ConvexSpectrum.profile cd od bd.measure_lt_top nd
  obtain ⟨_,l⟩ := ConvexSpectrum.profile cg og bg.measure_lt_top ng
  obtain ⟨A,B,C,q,h⟩ := CosineLaw.expansion l k
  obtain ⟨_,z⟩ := PositiveLoss.coercive od bd nd
  obtain ⟨_,w⟩ := PositiveLoss.coercive og bg ng
  have s := FirstMoment.strict z w q h
  have n : 0 < unitMass E := by unfold unitMass; positivity
  refine ⟨unitMass E*A,unitMass E*B,unitMass E*C,by positivity,by positivity,fun R r => ?_⟩
  rw [formula_normalized od.measurableSet bd.measure_lt_top og.measurableSet bg.measure_lt_top
    (zero_lt_one.trans_le r),mul_assoc,← mul_add,← mul_sub,abs_mul,abs_of_pos n,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h R r) n.le

end Continuum.NumberVariance
