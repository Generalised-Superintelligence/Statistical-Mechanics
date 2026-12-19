module

public import Dipolar.FirstBand

/-!
# The first ordinary stripe transition in a nonzero field

The estimate holds on both sides of the crossing. Vanishing of the
mixed difference and of W forces axial support and zero magnetization,
so the exact two-sided classification follows from the ordinary line
lemma. The proof includes the exchange and field endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open Dipolar.Stationary Dipolar.Neighbours Dipolar.FilterMoments
open Dipolar.EdgeInterpolation Dipolar.FirstBand Dipolar.StripeGeometry
open Dipolar.PlaneEnergy (energy)
open Dipolar.StripeEnergy (reference)
open Dipolar.StripeLaw (optimal)
namespace Dipolar.FirstTransition

variable {μ : Measure Config} [IsProbabilityMeasure μ] {J B : ℝ}

def range (J : ℝ) := |J - s 1| ≤ 34/100
def allowed (B : ℝ) := |B| ≤ 23/10000

theorem upper (a : range J) : J ≤ s 1 + 34/100 := by linarith only [(abs_le.mp a).2]

theorem mismatch_mean (μ : Measure Config) [IsProbabilityMeasure μ] :
    -(∫ x, n x ∂μ) ≤ (∫ x, mismatch x ∂μ) ∧
    (∫ x, n x ∂μ) - 1/2 ≤ (∫ x, mismatch x ∂μ) ∧ 0 ≤ ∫ x, mismatch x ∂μ := by
  have a : (∫ x, -n x ∂μ) ≤ ∫ x, mismatch x ∂μ :=
    integral_mono (Corners.integrable contN.neg) (Corners.integrable contMismatch)
      (fun x => (DiscreteSpins.bounds x).2.1)
  rw [integral_neg] at a
  have b : (∫ x, n x - 1/2 ∂μ) ≤ ∫ x, mismatch x ∂μ :=
    integral_mono (Corners.integrable (by fun_prop)) (Corners.integrable contMismatch)
      (fun x => (DiscreteSpins.bounds x).2.2.1)
  rw [integral_sub (Corners.integrable contN) (integrable_const _),integral_const,probReal_univ,one_smul] at b
  exact ⟨a,b,integral_nonneg fun x => (DiscreteSpins.bounds x).2.2.2⟩

theorem exchange {a b z : ℝ} (l : -a ≤ b) (r : a-1/2 ≤ b) :
    -(max 0 z) - 2*|z| * b ≤ -2*z*a := by
  rcases le_total 0 z with p|p
  · rw [max_eq_right p,abs_of_nonneg p]
    linarith only [mul_le_mul_of_nonneg_left r p]
  · rw [max_eq_left p,abs_of_nonpos p]
    linarith only [mul_le_mul_of_nonpos_left l p]

theorem coercive (inv : Invariant μ) (a : range J) (b : allowed B) :
    reference J (index J) + (12/10000)*(∫ x, W x ^ 2 ∂μ) +
      1/16000 * (∫ x, defect x ∂μ) ≤ energy μ J B := by
  obtain ⟨l,r,p⟩ := mismatch_mean μ
  have n : 0 ≤ ∫ x, W x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have e := exchange (z := J - s 1) l r
  have u : 2*|J - s 1| ≤ c-13/20 := by
    unfold range at a
    linarith only [a,FirstSquare.curvature]
  have f : 12/10000 ≤ 38/1000 - 16*|B| := by unfold allowed at b;linarith only [b]
  have h := mul_le_mul_of_nonneg_right u p
  rw [FirstBand.minimum]
  rw [FirstBand.first] at e h ⊢
  linarith only [e,h,mul_le_mul_of_nonneg_right f n,FirstIntegral.physical inv J B]

theorem lower (inv : Invariant μ) (a : range J) (b : allowed B) :
    reference J (index J) ≤ energy μ J B := by
  have n : 0 ≤ ∫ x, W x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have d : 0 ≤ ∫ x, defect x ∂μ := integral_nonneg fun _ => sq_nonneg _
  linarith only [coercive inv a b,n,d]

theorem all_flat (inv : Invariant μ) (z : (∫ x, defect x ∂μ) = 0) : ∀ᵐ x ∂μ, flat x := by
  have u := (integral_eq_zero_iff_of_nonneg (fun x => show 0 ≤ defect x from sq_nonneg _)
    (Corners.integrable contDefect)).mp z
  unfold flat
  rw [ae_all_iff]
  intro a
  filter_upwards [(inv a).quasiMeasurePreserving.ae u] with x hx
  exact sq_eq_zero_iff.mp hx

theorem classification (inv : Invariant μ) (a : range J) (b : allowed B) :
    energy μ J B = reference J (index J) ↔ ∀ᵐ x ∂μ, optimal J (index J) x := by
  have w := choice (upper a)
  refine ⟨?_,fun h => StripeMinimum.sufficient inv w h B⟩
  intro e
  have n : 0 ≤ ∫ x, W x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have d : 0 ≤ ∫ x, defect x ∂μ := integral_nonneg fun _ => sq_nonneg _
  have t := coercive inv a b
  have f := all_flat inv (by linarith only [t,e,n,d])
  have r : magnetization μ = 0 := abs_eq_zero.mp (le_antisymm
    (by linarith only [t,e,d,DiscreteSpins.field inv]) (abs_nonneg _))
  apply (StripeMinimum.axial inv w f).2.mp
  simpa only [energy,r,mul_zero,sub_zero] using e

end Dipolar.FirstTransition
