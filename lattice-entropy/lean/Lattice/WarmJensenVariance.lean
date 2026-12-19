module

public import Lattice.WarmJensenEigen
public import Lattice.LayerTransfer

@[expose] public section

noncomputable section
open MeasureTheory Set UnitAddTorus
open scoped Classical BigOperators
open Lattice.Symbol Lattice.Crystal

namespace Lattice.WarmJensen

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem integrable_rho (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) :
    Integrable (rho ha E i) := by
  simpa only [one_mul] using integrable_rho_mul ha E i (integrable_const (1:ℝ))

def gap (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) : ℝ :=
  ∫ t, (a t - level ha E i)^2 * rho ha E i t

theorem gap_nonneg (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) : 0 ≤ gap ha E i :=
  integral_nonneg fun t ↦ mul_nonneg (sq_nonneg _) (rho_nonneg ha E i t)

theorem integrable_gap (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) :
    Integrable (fun t ↦ (a t - level ha E i)^2 * rho ha E i t) := by
  let μ := level ha E i
  have hA := integrable_rho_mul ha E i ha.integral
  have hB := integrable_rho_mul ha E i ha.square
  have hρ := integrable_rho ha E i
  have hi := (hB.sub (hA.const_mul (2*μ))).add (hρ.const_mul (μ^2))
  refine hi.congr ?_
  exact ae_of_all _ fun t ↦ by dsimp [μ]; ring

theorem gap_eq (ha : Occupation a) (E : Finset (d → ℤ)) (i : E) :
    gap ha E i = (∫ t, a t^2 * rho ha E i t) - (level ha E i)^2 := by
  let μ := level ha E i
  have hA := integrable_rho_mul ha E i ha.integral
  have hB := integrable_rho_mul ha E i ha.square
  have hρ := integrable_rho ha E i
  have hSub : Integrable (fun t ↦ a t^2 * rho ha E i t - (2*μ)*(a t*rho ha E i t)) := hB.sub (hA.const_mul (2*μ))
  have he : (fun t ↦ (a t - μ)^2 * rho ha E i t) =
      fun t ↦ (a t^2 * rho ha E i t - (2*μ)*(a t*rho ha E i t)) + μ^2*rho ha E i t := by
    funext t
    ring
  unfold gap
  change (∫ t, (a t - μ)^2 * rho ha E i t) = _
  rw [he, integral_add hSub (hρ.const_mul (μ^2)),
    integral_sub hB (hA.const_mul (2*μ)), integral_const_mul, integral_const_mul,
    integral_a_rho, integral_rho]
  dsimp [μ]
  ring

/-- The total Jensen variance of the finite compression is exactly the
surface variance after subtracting its volume term. -/
theorem sum_gap (ha : Occupation a) (E : Finset (d → ℤ)) :
    (∑ i : E, gap ha E i) = SiteTrace.trace ha LayerTransfer.variance E -
      (E.card : ℝ) * ∫ t, LayerTransfer.variance (a t) := by
  have hs : (∑ i : E, level ha E i) = (E.card : ℝ) * ∫ t, a t := by
    rw [← sum_integral_rho ha E ha.integral]
    simp_rw [integral_a_rho]
  have hbulk : (∫ t, LayerTransfer.variance (a t)) = (∫ t, a t) - ∫ t, a t^2 := by
    have he : (fun t ↦ LayerTransfer.variance (a t)) = fun t ↦ a t - a t^2 := by
      funext t
      unfold LayerTransfer.variance
      ring
    rw [he, integral_sub ha.integral ha.square]
  have htrace : SiteTrace.trace ha LayerTransfer.variance E =
      (∑ i : E, level ha E i) - (∑ i : E, (level ha E i)^2) := by
    unfold SiteTrace.trace
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold LayerTransfer.variance level
    ring
  simp_rw [gap_eq]
  rw [Finset.sum_sub_distrib, sum_integral_rho ha E ha.square, htrace, hs, hbulk]
  ring

theorem excess_variance_nonneg (ha : Occupation a) (E : Finset (d → ℤ)) :
    0 ≤ SiteTrace.trace ha LayerTransfer.variance E - (E.card : ℝ) * ∫ t, LayerTransfer.variance (a t) := by
  rw [← sum_gap]
  exact Finset.sum_nonneg (fun i _ ↦ gap_nonneg ha E i)

end Lattice.WarmJensen
