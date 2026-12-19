module

public import Continuum.FourierRows

/-!
# The number-variance trace

The one-particle correlation operator is the Gram operator of the
restricted Fourier transform. For arbitrary measurable sets of finite
volume the diagonal series of C, C² and C − C² converge in every
Hilbert basis. Their sums are independent of that basis.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set FourierTransform Filter Topology
open scoped ComplexConjugate InnerProductSpace FourierTransform Pointwise
open Continuum.FiniteKernel Continuum.KernelProduct Continuum.CountKernel
open Continuum.FourierRows ContinuousLinearMap
namespace Continuum.FourierTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}
variable {ι : Type*}

abbrev Space (D : Set E) := Lp ℂ 2 (volume.restrict D)

variable (d : volume D < ⊤) (g : volume Γ < ⊤)

def transform : Space D →L[ℂ] Space Γ :=
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr d.ne
  letI : IsFiniteMeasure (volume.restrict Γ) := isFiniteMeasure_restrict.mpr g.ne
  operator (volume.restrict D) (volume.restrict Γ) FourierRows.bounded

def correlation : Space D →L[ℂ] Space D :=
  (adjoint (transform d g)).comp (transform d g)

def fluctuation := correlation d g - correlation d g ^ 2

def diagonal (A : Space D →L[ℂ] Space D) (b : HilbertBasis ι ℂ (Space D)) (i : ι) :=
  ⟪b i,A (b i)⟫_ℂ

theorem integral_form (f : Space D) :
    transform d g f =ᵐ[volume.restrict Γ] fun p => ∫ x in D, wave p x * f x := by
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr d.ne
  let _ : IsFiniteMeasure (volume.restrict Γ) := isFiniteMeasure_restrict.mpr g.ne
  exact apply_ae _ _ FourierRows.bounded f

theorem bases (D : Set E) :
    ∃ (w : Set (Space D)) (b : HilbertBasis w ℂ (Space D)), ⇑b = Subtype.val :=
  exists_hilbertBasis ℂ _

theorem self_adjoint : adjoint (correlation d g) = correlation d g := by
  rw [correlation,adjoint_comp,adjoint_adjoint]

private theorem separable (D : Set E) : TopologicalSpace.SeparableSpace (Space D) := by
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Space D) := Lp.SecondCountableTopology
  infer_instance

variable (b : HilbertBasis ι ℂ (Space D))

theorem first :
    HasSum (diagonal (correlation d g) b) (Complex.ofReal (volume.real D * (unitMass E * volume.real Γ))) := by
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr d.ne
  let _ : IsFiniteMeasure (volume.restrict Γ) := isFiniteMeasure_restrict.mpr g.ne
  rw [← mass_eq]
  let _ := separable D
  exact KernelTrace.first (volume.restrict D) (volume.restrict Γ) FourierRows.bounded b

theorem second (m : MeasurableSet Γ) :
    HasSum (diagonal (correlation d g ^ 2) b) (Complex.ofReal (mass D D Γ)) := by
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr d.ne
  let _ : IsFiniteMeasure (volume.restrict Γ) := isFiniteMeasure_restrict.mpr g.ne
  rw [← square_eq m]
  let _ := separable D
  exact KernelTrace.second (volume.restrict D) (volume.restrict Γ) FourierRows.bounded b

theorem variance_sum (a : MeasurableSet D) (m : MeasurableSet Γ) :
    HasSum (diagonal (fluctuation d g) b) (Complex.ofReal (variance D Γ)) := by
  rw [CountKernel.difference m g d a,Complex.ofReal_sub]
  refine ((first d g b).sub (second d g b m)).congr_fun fun _ => ?_
  simp only [fluctuation,diagonal,sub_apply,inner_sub_right]

theorem variance_trace (a : MeasurableSet D) (m : MeasurableSet Γ) :
    (∑' i, diagonal (fluctuation d g) b i) = Complex.ofReal (variance D Γ) :=
  (variance_sum d g b a m).tsum_eq

end Continuum.FourierTrace
