module

public import Lattice.CrossPsiKernel

/-! A bounded nonnegative thermal crossover term. -/

@[expose] public section
noncomputable section

open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
open Continuum.SinhWindow
namespace Lattice.CrossPsi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]
variable (σ : Measure X) (s : Surface X E)

def integrand (D : E → ℝ) (r : ℝ) (u : X) (t : ℝ) :=
  gap (rate s r u) t * D (t • s.normal u)

def inner (D : E → ℝ) (r : ℝ) (u : X) :=
  π⁻¹ * ∫ t : ℝ, integrand s D r u t

/-- The difference of the cold and thermal kernels, tested against the
bounded displacement deficit. -/
def psi (D : E → ℝ) (r : ℝ) :=
  ∫ u, inner s D r u ∂σ

theorem measurable_integrand (D : E → ℝ) (mD : Measurable D) (r : ℝ) :
    Measurable (fun p : X × ℝ => integrand s D r p.1 p.2) := by
  unfold integrand gap kernel rate
  have hn := s.meas
  have hv := s.valid
  fun_prop

theorem integrable_inner (D : E → ℝ) {M : ℝ}
    (mD : Measurable D) (hD : ∀ x, D x ∈ Icc 0 M) (_hM : 0 ≤ M)
    {r : ℝ} (hr : 0 < r) (u : X) : Integrable (integrand s D r u) := by
  have hi := (gap_integral (rate_pos s hr u)).1
  apply (hi.const_mul M).mono'
  · exact ((measurable_integrand s D mD r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · apply ae_of_all
    intro t
    have g := gap_nonneg (rate s r u) t
    unfold integrand
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg g (hD _).1),mul_comm M]
    exact mul_le_mul_of_nonneg_left (hD _).2 g

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem inner_nonneg (D : E → ℝ) {M : ℝ} (hD : ∀ x, D x ∈ Icc 0 M)
    (r : ℝ) (u : X) : 0 ≤ inner s D r u :=
  mul_nonneg (inv_nonneg.mpr pi_pos.le)
    (integral_nonneg fun _ => mul_nonneg (gap_nonneg _ _) (hD _).1)

theorem inner_bound (D : E → ℝ) {M : ℝ}
    (mD : Measurable D) (hD : ∀ x, D x ∈ Icc 0 M) (hM : 0 ≤ M)
    {r : ℝ} (hr : 0 < r) (u : X) :
    inner s D r u ≤ 2*M*r*(s.speed u)⁻¹ := by
  let a := rate s r u
  have ha := rate_pos s hr u
  have hg := gap_integral ha
  have upper : (∫ t, integrand s D r u t) ≤ M*∫ t, gap a t := by
    rw [← integral_const_mul]
    apply integral_mono (integrable_inner s D mD hD hM hr u) (hg.1.const_mul M)
    intro t
    unfold integrand
    calc
      _ ≤ gap a t*M := mul_le_mul_of_nonneg_left (hD _).2 (gap_nonneg _ _)
      _ = _ := mul_comm _ _
  unfold inner
  calc
    _ ≤ π⁻¹*(M*∫ t, gap a t) := mul_le_mul_of_nonneg_left upper (inv_nonneg.mpr pi_pos.le)
    _ ≤ π⁻¹*(M*(2*a)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hg.2 hM) (inv_nonneg.mpr pi_pos.le)
    _ = _ := by
      dsimp [a,rate]
      rw [div_eq_mul_inv]
      field_simp [pi_ne_zero]

theorem measurable_inner (D : E → ℝ) (mD : Measurable D) (r : ℝ) :
    Measurable (inner s D r) :=
  measurable_const.mul (measurable_integrand s D mD r).stronglyMeasurable.integral_prod_right'.measurable

variable [IsFiniteMeasure σ]

theorem integrable_outer (D : E → ℝ) {M K : ℝ}
    (mD : Measurable D) (hD : ∀ x, D x ∈ Icc 0 M) (hM : 0 ≤ M)
    {r : ℝ} (hr : 0 < r) (hK : ∀ u, (s.speed u)⁻¹ ≤ K) :
    Integrable (inner s D r) σ := by
  apply (integrable_const (2*M*r*K)).mono' (measurable_inner s D mD r).aestronglyMeasurable
  apply ae_of_all
  intro u
  rw [Real.norm_eq_abs,abs_of_nonneg (inner_nonneg s D hD r u)]
  exact (inner_bound s D mD hD hM hr u).trans
    (mul_le_mul_of_nonneg_left (hK u) (by positivity))

omit [IsFiniteMeasure σ] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem psi_nonneg (D : E → ℝ) {M : ℝ} (hD : ∀ x, D x ∈ Icc 0 M) (r : ℝ) :
    0 ≤ psi σ s D r :=
  integral_nonneg fun u => inner_nonneg s D hD r u

theorem psi_bound (D : E → ℝ) {M K : ℝ}
    (mD : Measurable D) (hD : ∀ x, D x ∈ Icc 0 M) (hM : 0 ≤ M)
    {r : ℝ} (hr : 0 < r) (hK : ∀ u, (s.speed u)⁻¹ ≤ K) :
    psi σ s D r ≤ (2*M*K*σ.real univ)*r := by
  have hI := integrable_outer σ s D mD hD hM hr hK
  have h : psi σ s D r ≤ ∫ _ : X, (2*M*r*K) ∂σ :=
    integral_mono hI (integrable_const _) (fun u =>
      (inner_bound s D mD hD hM hr u).trans (mul_le_mul_of_nonneg_left (hK u) (by positivity)))
  rw [integral_const,smul_eq_mul] at h
  exact h.trans_eq (by ring)

#print axioms integrable_inner
#print axioms integrable_outer
#print axioms psi_bound

end Lattice.CrossPsi
