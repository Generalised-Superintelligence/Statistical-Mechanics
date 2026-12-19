module

public import Continuum.HalfLocalTraceRows
public import Continuum.ChordSquareWave

/-!
# The localized trace of an integrable band kernel

Bounded Fourier rows are admissible tests. Their product is bounded
on every spatial window, so absolute product integrability justifies
Fubini. The null diagonal removes the exceptional points in the
explicit sine-kernel formula.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Classical
open Continuum.Band (Window Dom)
open Continuum.RoundWindow (reference)
open Continuum.SignedDuality (weightOf)
open Continuum.HalfPhase (Test μ square)
open Continuum.FourierRows (wave)
open Continuum.HalfOccupation (both)

namespace Continuum.HalfLocalTrace

local notation "Γ" => (reference ℝ)
local notation "Op" => (Dom Γ →L[ℂ] Dom Γ)

local instance : IsFiniteMeasure μ := HalfPhase.finite
local instance (X : Window ℝ) : IsFiniteMeasure (ν X) :=
  isFiniteMeasure_restrict.mpr (Band.finite X).ne

def waveProduct (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  wave x p.1 * conj (wave x p.2)

def sineKernel (R : ℝ) (p : ℝ × ℝ) : ℂ :=
  ↑(Real.sin (R*(p.1-p.2))/(Real.pi*(p.1-p.2)))

theorem waveProduct_norm (x : ℝ) (p : ℝ × ℝ) :
    ‖waveProduct x p‖ = CountKernel.unitMass ℝ := by
  rw [waveProduct,norm_mul,RCLike.norm_conj,FourierRows.amplitude,FourierRows.amplitude,← sq,
    Real.sq_sqrt (by unfold CountKernel.unitMass; positivity)]

theorem waveProduct_measurable :
    Measurable (Function.uncurry waveProduct) := by
  unfold Function.uncurry waveProduct wave FourierRows.phase
  fun_prop

theorem off_diagonal : ∀ᵐ p : ℝ × ℝ ∂square, p.1 ≠ p.2 := by
  rw [ae_iff]
  simp only [not_not]
  change μ.prod μ {p : ℝ × ℝ | p.1 = p.2} = 0
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h (p : ℝ) : Prod.mk p ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {p} := by
    ext q
    simp [eq_comm]
  simp [h]

/-- The kernel paired with the Fourier rows is integrable jointly on
every finite spatial window and the frequency square. -/
theorem joint_integrable (X : Window ℝ) (k : ℝ × ℝ → ℂ)
    (hi : Integrable k square) :
    Integrable (fun z : ℝ × (ℝ × ℝ) => k z.2 * waveProduct z.1 z.2)
      ((ν X).prod square) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => k z.2) ((ν X).prod square) :=
    hi.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine ((integrable_const (μ := ν X) (CountKernel.unitMass ℝ)).mul_prod hi.norm).mono'
    (hm.mul waveProduct_measurable.aestronglyMeasurable) ?_
  exact ae_of_all _ (fun z => by
    change ‖k z.2 * waveProduct z.1 z.2‖ ≤ CountKernel.unitMass ℝ * ‖k z.2‖
    rw [norm_mul,waveProduct_norm,mul_comm ‖k z.2‖])

/-- The assumed band matrix-element formula can be tested on every
Fourier evaluation vector. Its phase factors have the indicated order. -/
theorem row_form (T : Op) (k : ℝ × ℝ → ℂ)
    (h : ∀ f g : Dom Γ, Test f → Test g →
      ⟪f,T g⟫_ℂ = ∫ z, k z * (conj (f z.1) * g z.2) ∂square) (x : ℝ) :
    ⟪PlaneRow.row Γ x,T (PlaneRow.row Γ x)⟫_ℂ =
      ∫ z, k z * waveProduct x z ∂square := by
  rw [h _ _ (row_test x) (row_test x)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (PlaneRow.acts Γ x),
    Measure.quasiMeasurePreserving_snd.ae (PlaneRow.acts Γ x)] with z hp hq
  rw [hp,hq,starRingEnd_self_apply,waveProduct]

theorem sine_ae {R : ℝ} (hR : 0 < R) (k : ℝ × ℝ → ℂ) :
    (fun z => ∫ x in (both R).region, k z * waveProduct x z) =ᵐ[square]
      fun z => k z * sineKernel R z := by
  filter_upwards [off_diagonal] with z hz
  rw [integral_const_mul]
  change k z * (∫ x in (IntervalShells.segment (-R) R).region,
    wave x z.1 * conj (wave x z.2)) = _
  rw [ChordSquare.wave_integral hR hz]
  rfl

/-- The evaluated sine kernel multiplied by any integrable band kernel
is integrable on the band square. -/
theorem sine_integrable {R : ℝ} (hR : 0 < R) (k : ℝ × ℝ → ℂ)
    (hi : Integrable k square) :
    Integrable (fun z => k z * sineKernel R z) square :=
  (joint_integrable (both R) k hi).integral_prod_right.congr (sine_ae hR k)

/-- The localized trace equals the exact band integral after evaluation
of the finite-interval Fourier pairing. -/
theorem formula {R : ℝ} (hR : 0 < R) (T : Op) (k : ℝ × ℝ → ℂ)
    (hi : Integrable k square)
    (h : ∀ f g : Dom Γ, Test f → Test g →
      ⟪f,T g⟫_ℂ = ∫ z, k z * (conj (f z.1) * g z.2) ∂square) :
    weightOf (both R) Γ T =
      ∫ z, k z * ↑(Real.sin (R*(z.1-z.2))/(Real.pi*(z.1-z.2))) ∂square := by
  rw [row_trace]
  simp_rw [row_form T k h]
  change (∫ x, ∫ z, k z * waveProduct x z ∂square ∂ν (both R)) = _
  rw [integral_integral_swap (f := fun x z => k z * waveProduct x z)
    (joint_integrable (both R) k hi)]
  exact integral_congr_ae (sine_ae hR k)

#print axioms joint_integrable
#print axioms sine_integrable
#print axioms formula

end Continuum.HalfLocalTrace
