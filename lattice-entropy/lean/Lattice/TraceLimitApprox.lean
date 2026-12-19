module

public import Lattice.TraceLimitPolynomial

/-! Approximation in derivative variation by polynomial tests. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Polynomial
open scoped Classical
open Lattice.LayerTransfer
namespace Lattice.TraceLimit

def anti (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ p.support, monomial (k+1) (p.coeff k / (k+1 : ℝ))

theorem anti_deriv (p : ℝ[X]) : (anti p).derivative = p := by
  rw [anti, derivative_sum]
  calc
    _ = ∑ k ∈ p.support, monomial k (p.coeff k) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [derivative_monomial, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [div_mul_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]
    _ = p := p.sum_monomial_eq

theorem anti_zero (p : ℝ[X]) : (anti p).eval 0 = 0 := by
  simp [anti, Polynomial.eval_finsetSum, eval_monomial]

theorem anti_primitive (p : ℝ[X]) : Primitive (anti p).eval p.eval := by
  apply primitive_of_deriv p.continuous
  intro x
  simpa only [anti_deriv] using (anti p).hasDerivAt x

theorem polynomial_approx {f g : ℝ → ℝ} (h : Primitive f g) (z : ZeroBoundary f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℝ[X], p.eval 0 = 0 ∧ Primitive p.eval p.derivative.eval ∧
      (∫ t in Ioc (0:ℝ) 1, |g t - p.derivative.eval t|) ≤ ε := by
  obtain ⟨F,G,M,_,_,c,_,hFG,_,_,happrox⟩ := approximate h z (ε := ε/3) (by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 G c.continuousOn (ε/3) (by positivity)
  refine ⟨anti p, anti_zero _, ?_, ?_⟩
  · rw [anti_deriv]
    exact anti_primitive p
  rw [anti_deriv]
  have hpI : IntegrableOn p.eval (Ioc (0:ℝ) 1) := (p.continuous.intervalIntegrable 0 1).1
  have hG : IntegrableOn G (Ioc (0:ℝ) 1) := hFG.1
  have b : (∫ t in Ioc (0:ℝ) 1, |G t-p.eval t|) ≤ ε/3 := by
    have bd : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), ‖G t-p.eval t‖ ≤ ε/3 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hp t (Ioc_subset_Icc_self ht)).le
    simpa [Real.norm_eq_abs, Measure.real, Real.volume_Ioc] using
      (integral_mono_ae (hG.sub hpI).abs (integrable_const (ε/3)) (by
        filter_upwards [bd] with x hx
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using hx))
  have b' : (∫ t in Ioc (0:ℝ) 1, |g t-p.eval t|) ≤
      ∫ t in Ioc (0:ℝ) 1, |g t-G t| + |G t-p.eval t| := by
    apply integral_mono (h.1.sub hpI).abs ((h.1.sub hG).abs.add (hG.sub hpI).abs)
    intro x
    exact abs_sub_le _ _ _
  have ia : IntegrableOn (fun t => |g t - G t|) (Ioc (0:ℝ) 1) := (h.1.sub hG).abs
  have ib : IntegrableOn (fun t => |G t - p.eval t|) (Ioc (0:ℝ) 1) := (hG.sub hpI).abs
  rw [integral_add ia ib] at b'
  linarith

#print axioms polynomial_approx

end Lattice.TraceLimit
