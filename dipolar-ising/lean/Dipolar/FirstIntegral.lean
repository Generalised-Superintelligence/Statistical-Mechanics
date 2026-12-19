module

public import Dipolar.Clipping

/-!
# The physical energy bound from the Fourier square

The product of two cosine modes averages the two reflected
displacements. Reflection of the interaction removes the averaging
after summation. We then integrate the four spin-filter identities.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open Dipolar.Stationary Dipolar.Torus Dipolar.SpectralLaw Dipolar.Neighbours
open Dipolar.PlaneKernel Dipolar.PlaneEnergy Dipolar.SpectralGap
open Dipolar.FilterMoments Dipolar.EdgeInterpolation
open Dipolar.Corners (east north)

namespace Dipolar.FirstIntegral

def term (a : Site) (t : Space) := interaction a * (mode (a.1,0) t * mode (0,a.2) t)
def potential (t : Space) := (∑' a, term a t)/2

theorem point (t : Space) :
    base + m * q t + c * w t + 13/20 * (u t * (q t+1/4)) + 38/1000 * w t ^ 2 +
    1/1000 * u t ≤ potential t := by
  obtain ⟨x,y,e⟩ := angles t
  have k (a : Site) : term a t = interaction a * FourierSquare.mode x y a := by
    simp [term,e,FourierSquare.mode]
  have Q : q t = FirstSquare.q x y := by simp [q,e,east,north,FirstSquare.q]
  have U : u t = FirstSquare.corner x y := by
    simp only [u,east,north,e,FirstSquare.corner,AngularProduct.coord,
      Int.cast_zero,Int.cast_one,zero_mul,one_mul,zero_add,add_zero]
    ring
  simp only [potential,k,w,Q,U]
  rw [← mul_assoc (13/20:ℝ)]
  exact FirstSquare.hermite x y

variable {μ : Measure Config} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure Space}

theorem term_int (ν : ProbabilityMeasure Space) (a : Site) :
    Integrable (term a) (ν : Measure Space) :=
  (cross_integrable ν a).const_mul _

theorem series (ν : ProbabilityMeasure Space) :
    Summable (fun a => ∫ t, ‖term a t‖ ∂(ν : Measure Space)) := by
  refine PlaneKernel.summable.of_nonneg_of_le (fun _ =>
    integral_nonneg (fun _ => norm_nonneg _)) fun a => ?_
  refine le_trans (integral_mono (term_int ν a).norm (integrable_const
    (interaction a)) (fun t => ?_)) ?_
  · rw [term,norm_mul,Real.norm_of_nonneg (PlaneKernel.nonnegative a),norm_mul]
    exact mul_le_of_le_one_right (PlaneKernel.nonnegative _)
      ((mul_le_of_le_one_right (norm_nonneg _) (Torus.bounded _ _)).trans (Torus.bounded _ _))
  · simp

theorem potential_int (ν : ProbabilityMeasure Space) : Integrable potential (ν : Measure Space) :=
  (sum_integrable (term_int ν) (series ν)).div_const _

theorem integral (inv : Invariant μ) (p : Represents (pair μ) ν) :
    (∫ t, potential t ∂(ν : Measure Space)) = (∑' a, interaction a * pair μ a)/2 := by
  have e (a : Site) : (∫ t, term a t ∂(ν : Measure Space)) =
      (interaction a * pair μ a + interaction (reflect a) * pair μ (reflect a))/2 := by
    unfold term
    rw [integral_const_mul,cross_int p]
    rcases a with ⟨i,j⟩
    simp only [joint,reflect,Equiv.coe_fn_mk,even_right]
    ring
  have r : Summable (fun a => interaction a * pair μ a) := abs_sum (bound_one (correlation inv))
  have rr : Summable (fun a => interaction (reflect a) * pair μ (reflect a)) :=
    r.comp_injective reflect.injective
  unfold potential
  rw [integral_div,← integral_tsum_of_summable_integral_norm (term_int ν) (series ν)]
  simp_rw [e]
  rw [tsum_div_const,r.tsum_add rr,reflect.tsum_eq (fun a => interaction a * pair μ a)]
  ring

theorem split {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t, f t + g t ∂(ν : Measure Space)) =
      (∫ t, f t ∂(ν : Measure Space)) + ∫ t, g t ∂(ν : Measure Space) :=
  integral_add (LinearFilter.integrable hf) (LinearFilter.integrable hg)

theorem bound (inv : Invariant μ) :
    base + m * (∫ x, n x ∂μ) + c * (∫ x, mismatch x ∂μ) +
      13/20 * ((∫ x, tilt x ∂μ)/16) + 38/1000 * (∫ x, W x ^ 2 ∂μ) +
      1/1000 * ((∫ x, defect x ∂μ)/16) ≤ (∑' a, interaction a * pair μ a)/2 := by
  obtain ⟨ν,p⟩ := spectrum inv
  have h := integral_mono (f := fun t => base + m * q t + c * w t + 13/20 * (u t * (q t+1/4)) +
      38/1000 * w t ^ 2 + 1/1000 * u t) (LinearFilter.integrable (by fun_prop))
      (potential_int ν) point
  rw [split,split,split,split,split] at h <;> try fun_prop
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul,integral inv p] at h
  rw [FilterMoments.first inv p,second inv p,tilted inv p,squared inv p,plaquette inv p]
  linarith only [h]

theorem physical (inv : Invariant μ) (J B : ℝ) :
    base + (m-2*J) * (∫ x, n x ∂μ) + (c-13/20) * (∫ x, mismatch x ∂μ) +
      (38/1000-16*|B|) * (∫ x, W x ^ 2 ∂μ) +
      1/16000 * (∫ x, defect x ∂μ) ≤ energy μ J B := by
  obtain ⟨ν,p⟩ := spectrum inv
  have a := le_abs_self (B*magnetization μ)
  rw [abs_mul] at a
  rw [energy,bulk,FilterMoments.exchange inv p]
  linarith only [bound inv,Clipping.loss inv,a,
    mul_le_mul_of_nonneg_left (DiscreteSpins.field inv) (abs_nonneg B)]

end Dipolar.FirstIntegral
