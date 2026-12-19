module

public import Continuum.ReferenceValue

/-!
# Subtracting the reference density from a spectral shift
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open Continuum.EndpointShift (Tails)
open Continuum.ShiftIntegral (coefficient)
open Continuum.RealResolvent (price test)
open Continuum.LogResolvent (ell)
open Continuum.LevelCount (mark count)
open Continuum.SpectrumCount (domain density Light)
open Continuum.SpectrumTrace (Test)
open Continuum.PositiveTrace (Spectrum)
open Continuum.RankExpansion (Resolves)
open ContinuousLinearMap InnerProductSpace
open Continuum.LogAllowance (estimate)
open Continuum.RankShift (signal difference)
namespace Continuum.ReferenceShift

def residual (g : ℝ → ℂ) (a : ℝ) (t : ℝ) := g t - a*LogShift.density t

variable {g : ℝ → ℂ} {q M a N : ℝ}

theorem mass (e : Tails domain g q M) (p : 0 < q)
    (S : Set ℝ) {r : ℝ}
    (h : (∫ t in S, ‖g t‖ ∂domain) ≤ M*r^(1-q))
    (j : (∫ t in S, ‖LogShift.density t‖ ∂domain) ≤ (2+q⁻¹)*r^(1-q)) (a : ℝ) :
    (∫ t in S, ‖residual g a t‖ ∂domain) ≤ (M+|a| * (2+q⁻¹))*r^(1-q) := by
  have v := (LogShift.tails p).integrable
  have u : Integrable (residual g a) domain := e.integrable.sub' (v.const_mul _)
  refine (integral_mono u.norm.integrableOn
    ((e.integrable.norm.integrableOn (s:=S)).add
      (v.norm.integrableOn.const_mul |a|)) ?_).trans ?_
  · intro t
    change ‖residual g a t‖ ≤ ‖g t‖ + |a| * ‖LogShift.density t‖
    rw [residual]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simp only [Pi.add_apply]
  rw [integral_add e.integrable.norm.integrableOn (v.norm.integrableOn.const_mul _),
    integral_const_mul,add_mul,mul_assoc]
  exact add_le_add h (mul_le_mul_of_nonneg_left j (abs_nonneg _))

theorem tails (e : Tails domain g q M) (p : 0 < q)
    (h : M+|a| * (2+q⁻¹) ≤ N) : Tails domain (residual g a) q N := by
  have j := LogShift.tails p
  refine ⟨e.supported,e.measurable.sub (measurable_const.mul j.measurable),
    e.integrable.sub' (j.integrable.const_mul _),?_,?_⟩
  · intro r l
    exact (mass e p _ (e.left _ l) (j.left _ l) a).trans
      (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg l.1.le _))
  intro r l
  exact (mass e p _ (e.right _ l) (j.right _ l) a).trans
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg l.1.le _))

theorem value {f : ℝ → ℝ} {w v : ℝ}
    (i : Integrable (fun t => Complex.ofReal (deriv f t)*g t) domain)
    (l : coefficient domain g f = Complex.ofReal v)
    (j : Integrable (fun t => Complex.ofReal (deriv f t)*LogShift.density t) domain)
    (k : coefficient domain LogShift.density f = Complex.ofReal w) (a : ℝ) :
    ‖coefficient domain (residual g a) f‖ = |v-a*w| := by
  have z (t : ℝ) : Complex.ofReal (deriv f t) * residual g a t =
      Complex.ofReal (deriv f t)*g t - a*(Complex.ofReal (deriv f t)*LogShift.density t) := by
    rw [residual,mul_sub,mul_left_comm]
  have m : coefficient domain (residual g a) f = Complex.ofReal (v-a*w) := by
    rw [Complex.ofReal_sub,Complex.ofReal_mul,← l,← k]
    simp_rw [coefficient,z,integral_sub i (j.const_mul _),integral_const_mul]
  rw [m,Complex.norm_real,Real.norm_eq_abs]

end Continuum.ReferenceShift
