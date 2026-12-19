module

public import Continuum.DampedPair

/-!
# Dilation in either Fourier variable

Rescale both the frequency and the mass. This leaves the first-order
part of the deficit unchanged. A difference of two such spectra is
precisely the cancellation needed in the Gaussian comparison.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.HeatTransfer Continuum.BlurError Continuum.DampedPair
namespace Continuum.ScaleSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b K : ℝ}

abbrev dilate (μ : Measure E) (a : ℝ) := a.toNNReal • μ.map (fun x => a⁻¹ • x)

structure Profile (μ : Measure E) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  shift : ∀ x y, |deficit μ (x+y) - deficit μ x| ≤ K*‖y‖
  cancel : ∀ a, 1 ≤ a → ∀ x, |a*deficit μ (a⁻¹ • x) - deficit μ x| ≤ K*‖x‖^2

def linearCost (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ℝ) :=
  K * ∫ z, ‖z‖ ∂stdGaussian E

omit [FiniteDimensional ℝ E] in
theorem image (μ : Measure E) (p : 0 ≤ a) {f : E → ℝ} (c : Continuous f) :
    ∫ z, f z ∂dilate μ a = a * ∫ z, f (a⁻¹ • z) ∂μ := by
  change (∫ z, f z ∂ENNReal.ofReal a • μ.map (fun x => a⁻¹ • x)) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal p,smul_eq_mul,
    integral_map (by fun_prop) c.aestronglyMeasurable]

omit [FiniteDimensional ℝ E] in
theorem rescale (μ : Measure E) (p : 0 ≤ a) (x : E) :
    deficit (dilate μ a) x = a*deficit μ (a⁻¹ • x) := by
  rw [deficit,image μ p (by unfold cost; fun_prop)]
  simp only [deficit,cost,real_inner_smul_left,real_inner_smul_right]

omit [FiniteDimensional ℝ E] in
theorem left (μ ν : Measure E) [IsFiniteMeasure ν] (p : 0 ≤ a) (r : ℝ) :
    pair (dilate μ a) ν r = a*pair μ ν (r*a⁻¹) := by
  unfold pair
  rw [image μ p (f := fun x => deficit ν (r • x)) ((Cosine.limit ν).comp (continuous_const.smul continuous_id))]
  simp only [smul_smul]

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem right (p : 0 ≤ a) (r : ℝ) :
    pair μ (dilate ν a) r = a*pair μ ν (r*a⁻¹) := by
  simp only [pair,rescale ν p,smul_smul,mul_comm a⁻¹ r,integral_const_mul]

variable (q : Profile μ K)
include q

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] [BorelSpace E] in
theorem bound (x : E) : deficit μ x ≤ K*‖x‖ := by
  have h := q.shift 0 x
  rw [zero_add,Cosine.zero,sub_zero] at h
  exact (le_abs_self _).trans h

theorem control : controlled μ (linearCost E K) := fun _ d => upper (bound q) d

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem translated (p : 0 < a) (x y : E) :
    |deficit (dilate μ a) (x+y) - deficit (dilate μ a) x| ≤ K*‖y‖ := by
  rw [rescale μ p.le,rescale μ p.le,smul_add,← mul_sub,abs_mul,abs_of_pos p]
  refine (mul_le_mul_of_nonneg_left (q.shift _ _) p.le).trans (le_of_eq ?_)
  rw [norm_smul_of_nonneg (inv_pos.mpr p).le]
  field_simp

theorem scaled_control (p : 0 < a) : controlled (dilate μ a) (linearCost E K) := by
  intro δ d
  refine upper (fun x => (le_abs_self _).trans ?_) d
  simpa only [zero_add,Cosine.zero,sub_zero] using translated q p 0 x

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
theorem match_pair (p : 1 ≤ a) : matchesAt (dilate μ a) μ (2*K) := by
  have v := zero_lt_one.trans_le p
  have n := q.nonneg
  refine ⟨by positivity,?_,?_⟩
  · intro x y
    rw [show deficit (dilate μ a) (x+y) - deficit μ (x+y) -
        (deficit (dilate μ a) x - deficit μ x) =
        (deficit (dilate μ a) (x+y) - deficit (dilate μ a) x) -
        (deficit μ (x+y) - deficit μ x) by ring]
    exact (abs_sub ..).trans ((add_le_add (translated q v x y)
      (q.shift x y)).trans (le_of_eq (by ring)))
  intro y
  rw [rescale μ v.le]
  exact (q.cancel a p y).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end Continuum.ScaleSpectrum
