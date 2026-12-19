module

public import Continuum.PencilBound
public import Continuum.LogResolvent

/-!
# The resolvent along a radial path and the scalar logarithm
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open scoped Classical
open Continuum.TraceWeight (pair Represents)
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res affine line regular cont)
open Continuum.PencilBound (Effect lower)
open Continuum.LogResolvent (ell)
namespace Continuum.RadialLog

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {z w t : ℝ}

theorem denominator (h : -1 < z) (p : w ∈ unit) (q : t ∈ unit) :
    0 < 1+t*(z*w) := by
  have d : t*w ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg q.1 p.1,(mul_le_of_le_one_right q.1 p.2).trans q.2⟩
  have k := PencilBound.scalar z d
  rw [one_mul,mul_left_comm z t] at k
  exact (PencilBound.positive h).trans_le k

theorem integral (h : -1 < z) (p : w ∈ unit) :
    (∫ t in (0:ℝ)..1, z*w/(1+t*(z*w))) = ell z w := by
  have c : ContinuousOn (fun t : ℝ => z*w/(1+t*(z*w))) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (by fun_prop) fun _ q => (denominator h p q).ne'
  have d (t : ℝ) (q : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => Real.log (1+t*(z*w))) (z*w/(1+t*(z*w))) t := by
    rw [uIcc_of_le zero_le_one] at q
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (z*w)).const_add 1).log
      (denominator h p q).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  simp only [one_mul,zero_mul,add_zero,Real.log_one,sub_zero,ell]

theorem unit_path (p : Effect A) (h : -1 < z) (q : t ∈ unit) :
    IsUnit (1+t • (z • A)) := by
  rw [smul_comm t z]
  exact PencilBound.invertible (PencilBound.path p q) h

omit [CompleteSpace H] in
theorem level (s : Spectrum A) (p : Effect A) (i : s.I) : s.level i ∈ unit := by
  have e := p (s.basis i)
  rw [quad,s.eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,s.basis.orthonormal.norm_eq_one,
    one_pow,RCLike.ofReal_one,one_pow,mul_one,Complex.ofReal_re] at e
  exact e

theorem eigen (s : Spectrum A) (p : Effect A) (h : -1 < z) (q : t ∈ unit) (i : s.I) :
    res (t • (z • A)) (s.basis i) =
      (Complex.ofReal (1+t*(z*s.level i)))⁻¹ • s.basis i := by
  have a := unit_path p h q
  have d : Complex.ofReal (1+t*(z*s.level i)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (denominator h (level s p i) q).ne'
  let M := 1+t • (z • A)
  have k : M (s.basis i) = (Complex.ofReal (1+t*(z*s.level i))) • s.basis i := by
    simp only [M,add_apply,smul_apply,s.eigen,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_mul,add_smul,one_smul,mul_smul,Complex.coe_smul]
    rfl
  have r : Ring.inverse M (M (s.basis i)) = s.basis i :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel M a) (s.basis i)
  rw [k,map_smul] at r
  exact (eq_inv_smul_iff₀ d).mpr r

end Continuum.RadialLog
