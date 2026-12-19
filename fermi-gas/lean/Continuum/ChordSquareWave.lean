module

public import Continuum.IntervalShells
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The exact plane-wave pairing on a symmetric spatial interval
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate RealInnerProductSpace
open Continuum.IntervalShells (segment)
open Continuum.FourierRows (wave)

namespace Continuum.ChordSquare

theorem wave_pair (x p q : ℝ) :
    wave x p * conj (wave x q) =
      (CountKernel.unitMass ℝ : ℂ) * Complex.exp ((↑(x*(q-p)):ℂ)*Complex.I) := by
  rw [mul_comm (wave x p),FourierRows.correlation x q p,FourierRows.phase,Real.inner_apply]
  rw [show -(x*(p-q)) = x*(q-p) by ring]

/-- Direct Fourier integration of the localized plane-wave projector. -/
theorem wave_integral {R p q : ℝ} (hR : 0 < R) (hpq : p ≠ q) :
    (∫ x in (segment (-R) R).region, wave x p * conj (wave x q)) =
      (↑(Real.sin (R * (p-q)) / (Real.pi * (p-q))) : ℂ) := by
  have hc : q-p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  change (∫ x in Ico (-R) R, wave x p * conj (wave x q)) = _
  simp_rw [wave_pair]
  rw [integral_const_mul, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have h := intervalIntegral.integral_comp_mul_right
    (f := fun y : ℝ => Complex.exp ((↑y : ℂ)*Complex.I))
    (a := -R) (b := R) hc
  rw [show -R*(q-p) = -(R*(q-p)) by ring, integral_exp_mul_I_eq_sin] at h
  rw [h, Complex.real_smul, CountKernel.unitMass, Module.finrank_self,pow_one,
    show R*(q-p) = -(R*(p-q)) by ring,Real.sin_neg]
  push_cast
  have hpn : (↑(p-q) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hpq
  have hqn : (↑(q-p) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpn,hqn,hπ]
  rw [show (↑q:ℂ)-↑p = -(↑p-↑q) by ring, div_neg, neg_neg]

#print axioms wave_integral

end Continuum.ChordSquare
