module

public import Continuum.EndpointShift

/-!
# Reduction to real resolvents without moment hypotheses
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Complex (I)
open Continuum.SimplePole (line re im)
open Continuum.LogisticResolvent (den R scale slope)
open Continuum.LogisticTransform (ray path)
open Continuum.ResolventWeight (weight loss)
open Continuum.LogisticContour (Test)
open Continuum.LogisticTransform (path_finite ray_finite)
open Continuum.TestDerivative (kernel)
open Continuum.ShiftTransform (Shift G)
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
namespace Continuum.RealResolvent

def test (z t : ℝ) := t/(1+z*t)

def price (z : ℝ) := 1+|z|+(1+z)⁻¹

variable {μ : Measure ℝ} {g : ℝ → ℂ} {q w M : ℝ}

theorem positive {t z : ℝ} (a : -1 < z) (p : t ∈ Ioo (0:ℝ) 1) : 0 < 1+z*t := by
  nlinarith only [p.2,mul_lt_mul_of_pos_right a p.1]

theorem derivative {t z : ℝ} (a : -1 < z) (p : t ∈ Ioo (0:ℝ) 1) :
    deriv (test z) t = 1/(1+z*t)^2 := by
  have l := hasDerivAt_id' t
  have j := l.div ((l.const_mul z).const_add 1) (positive a p).ne'
  have f : HasDerivAt (test z) (1/(1+z*t)^2) t := by
    rw [show 1/(1+z*t)^2 = (1*(1+z*t)-t*(z*1))/(1+z*t)^2 by ring]
    exact j
  exact f.deriv

theorem change_of_variable {t : ℝ} (p : t ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    LogisticResolvent.slope s t =
      (Real.exp (-s) : ℂ) * Complex.ofReal (deriv (test (Real.exp (-s)-1)) t) := by
  have h : -1 < Real.exp (-s)-1 := by linarith [Real.exp_pos (-s)]
  rw [derivative h p,LogisticResolvent.slope,den,← Complex.ofReal_exp]
  have u := Real.exp_pos s
  have n := (positive h p).ne'
  have j : Real.exp s/(t+(1-t)*Real.exp s)^2 =
      Real.exp (-s) * (1/(1+(Real.exp (-s)-1)*t)^2) := by
    have v : t+(1-t)*Real.exp s = Real.exp s * (1+(Real.exp (-s)-1)*t) := by
      rw [Real.exp_neg]
      field_simp
      ring
    rw [v,mul_pow,Real.exp_neg]
    rw [Real.exp_neg] at n
    field_simp
  exact_mod_cast j

theorem transform (e : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) 1) (g : ℝ → ℂ) (s : ℝ) :
    G μ g s = Real.exp (-s) * coefficient μ g (test (Real.exp (-s)-1)) := by
  rw [G,coefficient,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [e] with t k
  rw [change_of_variable k,mul_assoc]

theorem polynomial (s : ℝ) :
    0 ≤ price (Real.exp (-s)-1) ∧ price (Real.exp (-s)-1) ≤ Real.exp (4+|s|) := by
  rw [price,add_sub_cancel,← Real.exp_neg,neg_neg]
  constructor
  · positivity
  rw [Real.exp_add]
  have l := Real.one_le_exp (abs_nonneg s)
  have j := Real.exp_le_exp.mpr (le_abs_self s)
  have k := Real.exp_le_exp.mpr (neg_le_abs s)
  have h := Real.add_one_le_exp 4
  have t := abs_sub (Real.exp (-s)) 1
  rw [abs_of_pos (Real.exp_pos _),abs_one] at t
  nlinarith

theorem estimate {A k m r : ℝ} (z : 0 < r) (a : 0 ≤ A) (v : 0 ≤ m)
    (e : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) 1)
    (d : ∀ x : ℝ, -1 < x →
      ‖coefficient μ g (test x)‖ ≤ A * r^(-k) * price x^m) (s : ℝ) :
    ‖G μ g s‖ ≤ Real.exp (A+4*m - k*Real.log r + (m+1)*|s|) := by
  rw [transform e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h : -1 < Real.exp (-s)-1 := by linarith [Real.exp_pos (-s)]
  refine (mul_le_mul_of_nonneg_left (d _ h) (Real.exp_nonneg _)).trans ?_
  obtain ⟨i,j⟩ := polynomial s
  have l : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  refine (mul_le_mul (Real.exp_le_exp.mpr (neg_le_abs s))
    (mul_le_mul (mul_le_mul_of_nonneg_right l (Real.rpow_nonneg z.le (-k)))
      (Real.rpow_le_rpow i j v) (by positivity) (by positivity))
        (by positivity) (by positivity)).trans ?_
  rw [Real.rpow_def_of_pos z,← Real.exp_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

/-- Quantitative reduction in the continuum and lattice area laws. Only two
endpoint estimates at a single exponent are needed. The measure and density
may vary with the scale, while the constants are uniform. -/
theorem reduction {α : ℝ} (p : 0 < α) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ (k m A M : ℝ), 0 < k → 0 ≤ m → 0 ≤ A →
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ} {r : ℝ}, 0 < r →
        Tails μ g q M →
        (∀ z : ℝ, -1 < z → ‖coefficient μ g (test z)‖ ≤ A*r^(-k)*price z^m) →
        Integrable (fun t => Complex.ofReal (deriv (Renyi.entropy α) t) * g t) μ ∧
        ‖coefficient μ g (Renyi.entropy α)‖ ≤ K*r^(-η) := by
  obtain ⟨q,h,u⟩ := ContourRate.rate p
  refine ⟨q/2,⟨half_pos h.1,by linarith [h.2]⟩,?_⟩
  intro k m A M j v s
  obtain ⟨η,K,e,c,f⟩ := u k (m+1) (A+4*m) (∑' n, EndpointShells.major q M n) j (by linarith)
  exact ⟨η,K,e,c,fun z b d => f z (EndpointShift.weighted b h) (estimate z s v b.supported d)⟩

end Continuum.RealResolvent
