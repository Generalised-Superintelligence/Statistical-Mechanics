module

public import Continuum.HalfDifference
public import Continuum.ChordSquareFull
public import Continuum.HalfLocalTrace

/-!
# Symmetrizing the finite trace on the frequency square
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace
open scoped Real
open Continuum.Band (Dom kernel)
open Continuum.RoundWindow (reference)
open Continuum.IntervalHalf (half)
open Continuum.OffBandLog (band ell divided)
open Continuum.HalfPhase (μ square Test twist U flow)
open Continuum.TiltBound (tilt)
open Continuum.IntervalShells (segment)
open Continuum.HalfKernel (changeKernel motion rate speed vector)
open Continuum.HalfOscillation (oscillation)
open Continuum.HalfFlow (velocity)
open Continuum.HalfKernel (angle)
open Continuum.HalfLocalTrace (sineKernel)
open Continuum.HalfOccupation (two both occupation)
open Continuum.IntervalOscillation (boundary)
namespace Continuum.HalfSymmetry

def term (v R : ℝ) (z : ℝ × ℝ) := changeKernel v z * sineKernel R z

theorem reflected (R : ℝ) (z : ℝ × ℝ) : sineKernel R z.swap = sineKernel R z := by
  rcases z with ⟨p,q⟩
  simp only [sineKernel,Prod.swap_prod_mk]
  rw [← neg_sub p q,mul_neg,Real.sin_neg,mul_neg,neg_div_neg_eq]

theorem oscillating (v : ℝ) (z : ℝ × ℝ) :
    motion v z - motion v z.swap = -2 * ↑(Real.sin (v*angle z)) * Complex.I := by
  have a : angle z.swap = -angle z := by simp only [angle,Prod.fst_swap,Prod.snd_swap]; ring
  rw [motion,motion,a,mul_neg v,Complex.ofReal_neg,neg_mul_neg,mul_neg,← neg_mul,
    ← Complex.ofReal_neg,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,
    Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

theorem paired (v R : ℝ) (z : ℝ × ℝ) :
    term v R z + term v R z.swap =
      Complex.ofReal ((1/π^2)*(Real.sin (R*(z.1-z.2))/(z.1-z.2)^2 * Real.sin (v*angle z))) := by
  have m := oscillating v z
  have u : (↑(z.swap.1-z.swap.2):ℂ) = -↑(z.1-z.2) := by
    simp only [Prod.fst_swap,Prod.snd_swap]
    push_cast
    ring
  have c : changeKernel v z + changeKernel v z.swap =
      ↑(Real.sin (v*angle z)/(π*(z.1-z.2))) := by
    rw [changeKernel,changeKernel,u,div_neg,← sub_eq_add_neg,← sub_div,
      ← mul_sub,sub_sub_sub_cancel_right,m]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [term,term,reflected,← add_mul,c,sineKernel,← Complex.ofReal_mul]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

end Continuum.HalfSymmetry
