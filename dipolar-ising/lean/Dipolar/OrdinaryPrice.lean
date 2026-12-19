module

public import Dipolar.OrdinarySymbol

/-!
# Local cost at the first ordinary stripe tie

A triangle has cost four exactly when all three signs agree.
The two orientations in the planar average suffice, since each
two-point correlation equals its reflection through the origin.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw Dipolar.Neighbours
open Dipolar.PlaneKernel Dipolar.PlaneEnergy Dipolar.SpectralGap
open Dipolar.FilterMoments Dipolar.EdgeInterpolation Dipolar.FirstIntegral
open Dipolar.Corners (east north)
open Dipolar.LocalTriangle (planar test)
open Dipolar.Triangle (face cross)
open Dipolar.FirstBand (s)
namespace Dipolar.OrdinaryPrice

theorem raw (t : Space) :
    base + m * q t + c * w t + 13/10 * (u t * (q t+1/4)) +
    3/5 * u t ≤ potential t := by
  obtain ⟨x,y,e⟩ := angles t
  have k (a : Site) : term a t = interaction a * FourierSquare.mode x y a := by
    simp [term,e,FourierSquare.mode]
  have Q : q t = FirstSquare.q x y := by simp [q,e,east,north,FirstSquare.q]
  have U : u t = FirstSquare.corner x y := by
    simp only [u,east,north,e,FirstSquare.corner,AngularProduct.coord,
      Int.cast_zero,Int.cast_one,zero_mul,one_mul,zero_add,add_zero]
    ring
  simp only [potential,k,w,Q,U]
  rw [← mul_assoc (13/10:ℝ)]
  exact OrdinarySymbol.residual x y

theorem triangle (t : Space) :
    w t + 2*u t*(q t+1/4) = face 1 1 t / 8 := by
  obtain ⟨x,y,e⟩ := angles t
  simp only [w,FirstSquare.parity,q,u,east,north,face,cross,e]
  norm_num [Real.cos_two_mul]
  ring

theorem point (t : Space) :
    base + m*q t + (c-13/20)*w t + 13/160*face 1 1 t + 3/80*(16*u t) ≤ potential t := by
  linarith only [raw t,triangle t]

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem estimate (inv : Invariant μ) :
    (c-13/20) * (∫ x, mismatch x ∂μ) + 13/160 * (∫ x, planar 1 1 x ∂μ) +
      3/80 * (∫ x, defect x ∂μ) ≤ energy μ (s 1) 0 - StripeEnergy.reference (s 1) 1 := by
  obtain ⟨ν,p⟩ := spectrum inv
  have h := integral_mono
    (f := fun t => base + m*q t + (c-13/20)*w t + 13/160*face 1 1 t + 3/80*(16*u t))
    (LinearFilter.integrable (by fun_prop)) (potential_int ν) point
  rw [FirstIntegral.split,FirstIntegral.split,FirstIntegral.split,FirstIntegral.split] at h <;> try fun_prop
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul,FirstIntegral.integral inv p] at h
  rw [energy,bulk,FirstBand.one,FirstBand.first,FilterMoments.exchange inv p,FilterMoments.second inv p,
    LocalTriangle.planar_mean inv p,FilterMoments.plaquette inv p]
  rw [FilterMoments.first inv p]
  linarith only [h]

def price (x : Config) := 69/100 * mismatch x + 13/160 * planar 1 1 x + 3/80 * defect x

@[fun_prop] theorem continuous : Continuous price := by unfold price; fun_prop

theorem nearest (x : Config) : 0 ≤ mismatch x := by
  rcases DiscreteSpins.signed x with h|h|h|h|h <;> norm_num [mismatch,FirstSquare.parity,h]

theorem mono (a b : Site) (x : Config) : 0 ≤ test 1 a b x :=
  LocalTriangle.test_nn (Or.inl rfl) a b x

theorem triangles (x : Config) : 0 ≤ planar 1 1 x :=
  div_nonneg (add_nonneg (mono ..) (mono ..)) (by norm_num)

theorem nonnegative (x : Config) : 0 ≤ price x := by
  have a := nearest x
  have b := triangles x
  unfold price defect
  positivity

theorem bound (inv : Invariant μ) :
    (∫ x, price x ∂μ) ≤ energy μ (s 1) 0 - StripeEnergy.reference (s 1) 1 := by
  unfold price
  rw [Corners.add,Corners.add,integral_const_mul,integral_const_mul,integral_const_mul] <;> try fun_prop
  linarith only [estimate inv,mul_le_mul_of_nonneg_right
    (show 69/100 ≤ c-13/20 by linarith only [SharpEdge.curvature])
    (integral_nonneg (μ := μ) nearest)]

theorem finite {D : Finset Site} {x y : Config}
    (k : StripeLaw.optimal (s 1) 1 x) (t : FiniteChange.Agrees D x y) (A : Finset Site) :
    (∑ i ∈ A, price (shift i y)) ≤ FiniteChange.difference (s 1) D x y :=
  LocalPenalty.transfer StripeCell.preserved
    (fun _ _ inv m => StripeMinimum.sufficient inv (BandCost.chosen (le_refl 1)) m 0)
    k (StripePeierls.periodic k) t continuous nonnegative (fun _ _ inv => bound inv) A

end Dipolar.OrdinaryPrice
