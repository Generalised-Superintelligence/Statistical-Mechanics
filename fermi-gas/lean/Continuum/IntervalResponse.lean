module

public import Continuum.IntervalBalance
public import Continuum.IntervalShift
public import Continuum.IntervalMirror
public import Continuum.IntervalExterior

/-!
# Exact recovery of the shifted spectral trace from either side
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Classical
open Continuum.SquareFTC (unit)
open Continuum.ResolventPath (res)
open Continuum.PencilBound (Effect)
open Continuum.Band (Window Dom kernel data)
open Continuum.SignedDuality (spec effect weightOf)
open Continuum.MixedWindow (Cuts combined)
open Continuum.WindowHessian (overlap current)
open Continuum.RealResolvent (price)
open Continuum.SeparableResponse (attenuation)
open Continuum.ScaledMixed (scale)
open Continuum.UniformMixed (Gap)
open Continuum.WindowVariation (Variation)
open ContinuousLinearMap
open Continuum.VolumeTransport (pull Valid)
open Continuum.IntervalShells (segment)
open Continuum.RoundWindow (reference)
open Continuum.IntervalTransport (corrected sample)
open Continuum.IntervalSteps (radius outerTail)
open Continuum.RemoteInterval (referenceShift budget)
open Continuum.IntervalBalance (core pos neg gain loss center interiorPart exteriorPart exteriorSum)
namespace Continuum.IntervalResponse

variable {r z : ℝ}

def shift (r z : ℝ) :=
  Band.trace (core r) (reference ℝ) (fun t => (1+z)*(t/(1+z*t))-t)

def centered (r z : ℝ) := center (fun t => (shift r t : ℂ)) z

theorem ref : -1 < referenceShift := by unfold referenceShift; linarith [Real.exp_pos 1]

theorem inside (p : 0 < r) (h : -1 < z) :
    (shift r z : ℂ) = gain (core r) (pos r) z + gain (core r) (pos r) z := by
  rw [shift,← IntervalShift.substitution _ _ h]
  change gain (core r) (core r) z = _
  unfold core pos
  rw [IntervalBalance.gain_add _ _ p.le (show r ≤ 2*r by linarith)]
  unfold gain
  rw [← IntervalMirror.halves h,← IntervalMirror.halves (by norm_num : -1 < (0:ℝ))]

theorem twice (p : 0 < r) (h : -1 < z) :
    centered r z = interiorPart r z 0 + interiorPart r z 0 := by
  unfold centered interiorPart IntervalBalance.center
  simp only [radius,pow_zero,mul_one,inside p h,inside p ref,smul_add]
  abel

theorem split (p : 0 < r) (h : -1 < z) (s : ℝ) (q : 0 ≤ s) :
    loss (core r) (segment (-s) (2*r+s)) z - loss (core r) (core r) z =
      loss (core r) (neg s) z + loss (core r) (neg s) z := by
  unfold core IntervalBalance.neg
  rw [IntervalBalance.loss_add _ _ (neg_nonpos.mpr q) (by linarith : 0 ≤ 2*r+s),
    IntervalBalance.loss_add _ _ (by linarith : 0 ≤ 2*r) (by linarith : 2*r ≤ 2*r+s)]
  unfold loss
  rw [← IntervalMirror.exterior h,← IntervalMirror.exterior (by norm_num : -1 < (0:ℝ))]
  abel

theorem exhaustion (p : 0 < r) (h : -1 < z) :
    Tendsto (fun s : ℝ => loss (core r) (neg s) z + loss (core r) (neg s) z)
      atTop (𝓝 (shift r z : ℂ)) := by
  have l := (IntervalExterior.limit r h).sub_const (loss (core r) (core r) z)
  have e : (z:ℂ) * sample (core r) (core r) (reference ℝ) z - loss (core r) (core r) z =
      (shift r z : ℂ) := by
    rw [shift,← IntervalShift.substitution _ _ h,loss,← Complex.coe_smul,smul_eq_mul,
      Complex.ofReal_add,Complex.ofReal_one]
    ring
  rw [← e]
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s q
  exact split p h s q

theorem outer_limit (p : 0 < r) (h : -1 < z) :
    Tendsto (fun j => exteriorSum r z j + exteriorSum r z j) atTop (𝓝 (centered r z)) := by
  have t : Tendsto (radius r) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop p
  have a := ((exhaustion p h).comp t).sub
    (((exhaustion p ref).comp t).const_smul (Real.log (1+z)))
  refine a.congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply,exteriorSum,IntervalBalance.center,smul_add]
  abel

theorem balance (p : 0 < r) (h : -1 < z) (s : Summable (outerTail r z)) :
    interiorPart r z 0 = exteriorPart r z 0 + ∑' j, outerTail r z j := by
  have a := IntervalBalance.exterior_sum p s
  have b := tendsto_nhds_unique (outer_limit p h) (a.add a)
  rw [twice p h,← two_mul,← two_mul] at b
  exact mul_left_cancel₀ two_ne_zero b

/-- The same centered spectral trace is recovered from either local response.
The error is uniform in the radius and retains the field dependence. -/
theorem localization :
    ∃ k A : ℝ, 0 < k ∧ 0 ≤ A ∧
    ∀ r : ℝ, 1 ≤ r → ∀ z : ℝ, -1 < z →
      ∃ U V : ℂ, Tendsto (interiorPart r z) atTop (𝓝 U) ∧
        Tendsto (exteriorPart r z) atTop (𝓝 V) ∧
        ‖centered r z - (U+U)‖ ≤ 2*A*r^(-k)*budget z 1 ∧
        ‖centered r z - (V+V)‖ ≤ 4*A*r^(-k)*budget z 0 := by
  obtain ⟨k,A,c,d,g⟩ := IntervalSteps.limits
  refine ⟨k,A,c,d,?_⟩
  intro r l z h
  have p := zero_lt_one.trans_le l
  obtain ⟨⟨u,a,b⟩,⟨v,i,j⟩,s,e⟩ := g r l z h
  let U := u - IntervalBalance.offset (pos r) z
  let X := corrected (segment 0 0) (neg r) (reference ℝ) z 0
  let V := X - v
  have right (n : ℕ) : exteriorPart r z n = X - IntervalSteps.right r z n :=
    IntervalBalance.loss_eq _ _ _
  refine ⟨U,V,?_,?_,?_,?_⟩
  · rw [funext (IntervalBalance.gain_eq r z)]
    exact a.sub_const (IntervalBalance.offset (pos r) z)
  · rw [funext right]
    exact tendsto_const_nhds.sub i
  · rw [twice p h,show ∀ x y : ℂ, x+x-(y+y) = (x-y)+(x-y) by intros; abel]
    have q : ‖interiorPart r z 0 - U‖ ≤ A*r^(-k)*budget z 1 := by
      unfold U
      rw [IntervalBalance.gain_eq,sub_sub_sub_cancel_right]
      exact b
    exact (norm_add_le _ _).trans (by linarith)
  · have q : ‖exteriorPart r z 0 - V‖ ≤ A*r^(-k)*budget z 0 := by
      unfold V
      rw [right,sub_sub_sub_cancel_left,norm_sub_rev]
      exact j
    have w : ‖interiorPart r z 0 - V‖ ≤ 2*A*r^(-k)*budget z 0 := by
      rw [balance p h s,add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith)
    rw [twice p h,show ∀ x y : ℂ, x+x-(y+y) = (x-y)+(x-y) by intros; abel]
    exact (norm_add_le _ _).trans (by linarith)

end Continuum.IntervalResponse
