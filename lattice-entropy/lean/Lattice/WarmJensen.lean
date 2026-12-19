module

public import Lattice.WarmJensenVariance

@[expose] public section

noncomputable section
open MeasureTheory Set UnitAddTorus
open scoped Classical BigOperators
open Lattice.Symbol Lattice.Crystal

namespace Lattice.WarmJensen

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def TaylorBound (g dg : ℝ → ℝ) (u v ε : ℝ) : Prop :=
  ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |g y - g x - dg x * (y-x)| ≤ ε * (y-x)^2

theorem integrable_comp (ha : Occupation a) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun t ↦ g (a t)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  exact (integrable_const C).mono' (hg.measurable.comp ha.meas).aestronglyMeasurable
    (ae_of_all _ fun t ↦ hC _ (ha.bounds t))

/-- A scalar spectral density has mean given by its compression
eigenvalue. The affine Taylor term therefore integrates to zero. -/
theorem row_bound (ha : Occupation a) (E : Finset (d → ℤ)) (i : E)
    {g dg : ℝ → ℝ} {u v ε : ℝ} (h : ∀ t, a t ∈ Icc u v) (hg : Integrable (fun t ↦ g (a t)))
    (ht : TaylorBound g dg u v ε) :
    |g (level ha E i) - ∫ t, g (a t) * rho ha E i t| ≤ ε * gap ha E i := by
  let μ := level ha E i
  let R (t : UnitAddTorus d) := (g (a t) - g μ - dg μ * (a t - μ)) * rho ha E i t
  have hG := integrable_rho_mul ha E i hg
  have hA := integrable_rho_mul ha E i ha.integral
  have hρ := integrable_rho ha E i
  have h1 : Integrable (fun t ↦ g (a t) * rho ha E i t - g μ * rho ha E i t) := hG.sub (hρ.const_mul _)
  have h2 : Integrable (fun t ↦ a t * rho ha E i t - μ * rho ha E i t) := hA.sub (hρ.const_mul _)
  have hR : R = fun t ↦ (g (a t) * rho ha E i t - g μ * rho ha E i t) -
        dg μ * (a t * rho ha E i t - μ * rho ha E i t) := by
    funext t
    unfold R
    ring
  have hRint : Integrable R := by rw [hR]; exact h1.sub (h2.const_mul _)
  have hRsum : (∫ t, R t) = (∫ t, g (a t) * rho ha E i t) - g μ := by
    rw [hR, integral_sub h1 (h2.const_mul (dg μ)), integral_sub hG (hρ.const_mul (g μ)),
      integral_const_mul, integral_const_mul, integral_sub hA (hρ.const_mul μ), integral_const_mul,
      integral_rho, integral_a_rho]
    dsimp [μ]
    ring
  have hpoint (t : UnitAddTorus d) : |R t| ≤ ε * ((a t - μ)^2 * rho ha E i t) := by
    unfold R
    rw [abs_mul, abs_of_nonneg (rho_nonneg ha E i t)]
    exact (mul_le_mul_of_nonneg_right (ht μ (level_mem ha E i h) (a t) (h t))
      (rho_nonneg ha E i t)).trans_eq (by ring)
  calc
    _ = |∫ t, R t| := by rw [hRsum, abs_sub_comm]
    _ ≤ ∫ t, |R t| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm R
    _ ≤ ∫ t, ε * ((a t - μ)^2 * rho ha E i t) :=
      integral_mono hRint.abs ((integrable_gap ha E i).const_mul ε) hpoint
    _ = ε * gap ha E i := by rw [integral_const_mul]; rfl

/-- Taylor's quadratic remainder transfers the spectral Jensen
discrepancy of any test to the exact excess variance. The sole geometric
input is that the compression is taken on a finite set of lattice sites. -/
theorem trace_bound_integrable (ha : Occupation a) (E : Finset (d → ℤ))
    {g dg : ℝ → ℝ} {u v ε : ℝ} (h : ∀ t, a t ∈ Icc u v) (hg : Integrable (fun t ↦ g (a t)))
    (ht : TaylorBound g dg u v ε) :
    |SiteTrace.trace ha g E - (E.card : ℝ) * (∫ t, g (a t))| ≤
      ε * (SiteTrace.trace ha LayerTransfer.variance E - (E.card : ℝ) * (∫ t, LayerTransfer.variance (a t))) := by
  have he : SiteTrace.trace ha g E - (E.card : ℝ) * (∫ t, g (a t)) =
      ∑ i : E, (g (level ha E i) - ∫ t, g (a t) * rho ha E i t) := by
    rw [← sum_integral_rho ha E hg, Finset.sum_sub_distrib]
    rfl
  rw [he, ← sum_gap]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ row_bound ha E i h hg ht).trans_eq (Finset.mul_sum _ _ _).symm)

theorem trace_bound (ha : Occupation a) (E : Finset (d → ℤ))
    {g dg : ℝ → ℝ} {u v ε : ℝ} (h : ∀ t, a t ∈ Icc u v) (hg : Continuous g)
    (ht : TaylorBound g dg u v ε) :
    |SiteTrace.trace ha g E - (E.card : ℝ) * (∫ t, g (a t))| ≤
      ε * (SiteTrace.trace ha LayerTransfer.variance E - (E.card : ℝ) * (∫ t, LayerTransfer.variance (a t))) :=
  trace_bound_integrable ha E h (integrable_comp ha hg) ht

end Lattice.WarmJensen
