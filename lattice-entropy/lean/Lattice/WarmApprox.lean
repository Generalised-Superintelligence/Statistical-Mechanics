module

public import Lattice.WarmApproxPolynomial
public import Mathlib.Analysis.Convex.Deriv

/-!
# A quadratic residual bound for entropy approximation
-/

@[expose] public section
noncomputable section
open Set Polynomial
open scoped Classical
namespace Lattice.WarmApprox

private theorem between_distance {x y t : ℝ} (ht : t ∈ uIcc x y) :
    |t-x| ≤ |y-x| := by
  rcases mem_uIcc.mp ht with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1),
      abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    linarith [h.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr h.2),
      abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    linarith [h.1]

/-- A second derivative bound gives a uniform quadratic first-order
residual, valid in both directions and at the interval endpoints. -/
theorem taylor_bound {g : ℝ → ℝ} {u v ε : ℝ}
    (hg : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 g t) (hε : 0 ≤ ε)
    (h : ∀ t ∈ Icc u v, |deriv (deriv g) t| ≤ ε)
    {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    |(g y-g x)-deriv g x*(y-x)| ≤ ε*(y-x)^2 := by
  have d (t : ℝ) (ht : t ∈ Icc u v) : DifferentiableAt ℝ g t :=
    (hg t ht).differentiableAt (by norm_num)
  have d₂ (t : ℝ) (ht : t ∈ Icc u v) : DifferentiableAt ℝ (deriv g) t :=
    ((hg t ht).derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have lip (t : ℝ) (ht : t ∈ Icc u v) : |deriv g t - deriv g x| ≤ ε*|t-x| := by
    have e := Convex.norm_image_sub_le_of_norm_deriv_le d₂
      (fun z hz => by simpa only [Real.norm_eq_abs] using h z hz) (convex_Icc u v) hx ht
    simpa only [Real.norm_eq_abs] using e
  let r := fun t => g t-g x-deriv g x*(t-x)
  have rd (t : ℝ) (ht : t ∈ uIcc x y) : HasDerivAt r (deriv g t-deriv g x) t := by
    have z := (hasDerivAt_id' t).sub_const x
    have a := ((d t (uIcc_subset_Icc hx hy ht)).hasDerivAt.sub_const (g x)).sub
      (z.const_mul (deriv g x))
    change HasDerivAt ((fun s => g s-g x) - (fun s => deriv g x*(s-x)))
      (deriv g t-deriv g x) t
    simpa only [mul_one] using a
  have b (t : ℝ) (ht : t ∈ uIcc x y) : ‖deriv r t‖ ≤ ε*|y-x| := by
    rw [(rd t ht).deriv,Real.norm_eq_abs]
    exact (lip t (uIcc_subset_Icc hx hy ht)).trans
      (mul_le_mul_of_nonneg_left (between_distance ht) hε)
  have e := Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (rd t ht).differentiableAt)
    b (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  simp only [r,sub_self,mul_zero,sub_zero,Real.norm_eq_abs] at e
  rw [mul_assoc,← sq,sq_abs] at e
  exact e

private theorem quad_deriv2 (c t : ℝ) :
    (monomial 2 c).derivative.derivative.eval t = 2*c := by
  norm_num [mul_comm]

/-- Convexity and concavity of the quadratic perturbations give the
two-sided Jensen estimate for any probability weights. -/
theorem convex_concave {g : ℝ → ℝ} {u v ε : ℝ}
    (hg : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 g t) (hε : 0 ≤ ε)
    (h : ∀ t ∈ Icc u v, |deriv (deriv g) t| ≤ ε) :
    ConvexOn ℝ (Icc u v) (fun t => g t+ε*t^2) ∧
      ConcaveOn ℝ (Icc u v) (fun t => g t-ε*t^2) := by
  have smooth (c : ℝ) (t : ℝ) (ht : t ∈ Icc u v) :
      ContDiffAt ℝ 2 (fun s => g s-(monomial 2 c).eval s) t :=
    residual_smooth (hg t ht) _
  have lower : ConvexOn ℝ (Icc u v) (fun t => g t-(monomial 2 (-ε)).eval t) := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc u v)
    · exact fun t ht => ((smooth (-ε) t ht).differentiableAt (by norm_num)).differentiableWithinAt
    · exact fun t ht => (((smooth (-ε) t ht).derivWithin (m:=1)
        (by norm_num)).differentiableAt (by norm_num)).differentiableWithinAt
    · intro t ht
      change 0 ≤ deriv (deriv (fun s => g s-(monomial 2 (-ε)).eval s)) t
      rw [residual_deriv2 (hg t ht),quad_deriv2]
      linarith [(abs_le.mp (h t ht)).1]
  have upper : ConcaveOn ℝ (Icc u v) (fun t => g t-(monomial 2 ε).eval t) := by
    apply concaveOn_of_deriv2_nonpos' (convex_Icc u v)
    · exact fun t ht => ((smooth ε t ht).differentiableAt (by norm_num)).differentiableWithinAt
    · exact fun t ht => (((smooth ε t ht).derivWithin (m:=1)
        (by norm_num)).differentiableAt (by norm_num)).differentiableWithinAt
    · intro t ht
      change deriv (deriv (fun s => g s-(monomial 2 ε).eval s)) t ≤ 0
      rw [residual_deriv2 (hg t ht),quad_deriv2]
      linarith [(abs_le.mp (h t ht)).2]
  exact ⟨by simpa [Polynomial.eval_monomial,neg_mul,sub_neg_eq_add] using lower,
    by simpa [Polynomial.eval_monomial] using upper⟩

/-- A single polynomial captures the second derivative and controls the
quadratic residual of the Rényi test on the interior interval. -/
theorem entropy_approximation (α : ℝ) (hα : 0 < α) {u v : ℝ} (hu : 0 < u)
    (hv : v < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X],
      (∀ t ∈ Icc u v, |deriv (deriv (fun s => Continuum.Renyi.entropy α s-p.eval s)) t| ≤ ε) ∧
      (∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
        |((Continuum.Renyi.entropy α y-p.eval y)-(Continuum.Renyi.entropy α x-p.eval x)) -
          deriv (fun s => Continuum.Renyi.entropy α s-p.eval s) x*(y-x)| ≤ ε*(y-x)^2) ∧
      ConvexOn ℝ (Icc u v) (fun t => Continuum.Renyi.entropy α t-p.eval t+ε*t^2) ∧
      ConcaveOn ℝ (Icc u v) (fun t => Continuum.Renyi.entropy α t-p.eval t-ε*t^2) := by
  obtain ⟨p,hp⟩ := entropy_approx α hα hu hv hε
  have smooth (t : ℝ) (ht : t ∈ Icc u v) :
      ContDiffAt ℝ 2 (fun s => Continuum.Renyi.entropy α s-p.eval s) t :=
    residual_smooth ((WarmCosine.entropy_smooth α
      ⟨hu.trans_le ht.1,ht.2.trans_lt hv⟩).of_le
      (by norm_num [WarmCosine.smoothOrder])) p
  exact ⟨p,hp,fun x hx y hy => taylor_bound smooth hε.le hp hx hy,
    convex_concave smooth hε.le hp⟩

end Lattice.WarmApprox
#print axioms Lattice.WarmApprox.taylor_bound
#print axioms Lattice.WarmApprox.entropy_approximation
