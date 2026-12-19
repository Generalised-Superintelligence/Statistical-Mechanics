module

public import Lattice.WarmCosine
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Polynomial approximation of the second derivative
-/

@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
open scoped Classical ENat
namespace Lattice.WarmApprox

/-- The primitive with zero constant term. -/
def primitive (p : ℝ[X]) : ℝ[X] :=
  p.sum (fun n a => monomial (n+1) (a/((n:ℝ)+1)))

theorem derivative_primitive (p : ℝ[X]) : (primitive p).derivative = p := by
  rw [primitive,Polynomial.sum_def,Polynomial.derivative_sum]
  conv_rhs => rw [p.as_sum_support]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Polynomial.derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)]

theorem derivative_twice (p : ℝ[X]) : (primitive (primitive p)).derivative.derivative = p := by
  rw [derivative_primitive,derivative_primitive]

theorem polynomial_smooth (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n p.eval := by
  simpa using p.contDiff_aeval (𝕜 := ℝ) n

theorem residual_smooth {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t)
    (p : ℝ[X]) : ContDiffAt ℝ 2 (fun s => f s-p.eval s) t :=
  hf.sub (polynomial_smooth p 2).contDiffAt

theorem residual_deriv2 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) (p : ℝ[X]) :
    deriv (deriv (fun s => f s-p.eval s)) t =
      deriv (deriv f) t-p.derivative.derivative.eval t := by
  have h : deriv (fun s => f s - p.eval s) =ᶠ[𝓝 t]
      (fun s => deriv f s-p.derivative.eval s) := by
    filter_upwards [hf.eventually (by norm_num)] with s hs
    have h₁ := deriv_sub (hs.differentiableAt (by norm_num))
      (p.hasDerivAt s).differentiableAt
    exact h₁.trans (by rw [p.deriv])
  rw [h.deriv_eq]
  have hd := (hf.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have e := deriv_sub hd (p.derivative.hasDerivAt t).differentiableAt
  change deriv (fun s => deriv f s - p.derivative.eval s) t =
    deriv (deriv f) t-p.derivative.derivative.eval t
  exact e.trans (by rw [p.derivative.deriv])

/-- Approximate the second derivative uniformly on a closed interval by
twice integrating a Weierstrass polynomial approximation. -/
theorem polynomial_approximation {f : ℝ → ℝ} {u v : ℝ}
    (hf : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 f t) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ t ∈ Icc u v, |deriv (deriv (fun s => f s-p.eval s)) t| ≤ ε := by
  have c : ContinuousOn (deriv (deriv f)) (Icc u v) := by
    intro t ht
    exact (((hf t ht).derivWithin (m:=1) (by norm_num)).derivWithin (m:=0)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn u v (deriv (deriv f)) c ε hε
  refine ⟨primitive (primitive q),fun t ht => ?_⟩
  rw [residual_deriv2 (hf t ht),derivative_twice,abs_sub_comm]
  exact (hq t ht).le

theorem entropy_approx (α : ℝ) (_hα : 0 < α) {u v : ℝ} (hu : 0 < u) (hv : v < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ t ∈ Icc u v,
      |deriv (deriv (fun s => Continuum.Renyi.entropy α s-p.eval s)) t| ≤ ε :=
  polynomial_approximation
    (fun t ht => (WarmCosine.entropy_smooth α
      ⟨hu.trans_le ht.1,ht.2.trans_lt hv⟩).of_le (by norm_num [WarmCosine.smoothOrder])) hε

end Lattice.WarmApprox
#print axioms Lattice.WarmApprox.polynomial_approximation
#print axioms Lattice.WarmApprox.entropy_approx
