module

public import Continuum.HalfPhase
public import Mathlib.Analysis.ODE.Gronwall

/-!
# From bounded matrix elements to the exact rational occupation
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
namespace Continuum.HalfFlow

local notation "Γ" => (reference ℝ)
local notation "Op" => (Dom Γ →L[ℂ] Dom Γ)

def Weak (A D : ℝ → Op) : Prop :=
  ∀ (t : ℝ) (f g : Dom Γ), Test f → Test g →
    HasDerivAt (fun v => ⟪f,A v g⟫_ℂ) ⟪f,D t g⟫_ℂ t

variable {A D : ℝ → Op} {C x y : ℝ} {S : Set ℝ}

theorem variation (d : Weak A D) (s : Convex ℝ S) (a : x ∈ S) (b : y ∈ S)
    (p : 0 ≤ C) (k : ∀ t ∈ S, ‖D t‖ ≤ C) : ‖A y - A x‖ ≤ C * ‖y-x‖ := by
  refine HalfPhase.estimate (by positivity) fun f g u w => ?_
  have e (t : ℝ) (ht : t ∈ S) : ‖⟪f,D t g⟫_ℂ‖ ≤ ‖f‖ * (C * ‖g‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((D t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (k t ht) (norm_nonneg _)))
      (norm_nonneg _))
  rw [sub_apply,inner_sub_right]
  refine (s.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (d t f g u w).hasDerivWithinAt) e a b).trans_eq ?_
  ring

theorem subtract (d : Weak A D) (B : Op) :
    Weak (fun t => A t - t • B) (fun t => D t - B) := by
  intro t f g u w
  have h := (d t f g u w).sub ((hasDerivAt_id' t).smul_const ⟪f,B g⟫_ℂ)
  simp only [sub_apply,smul_apply,inner_sub_right,inner_smul_right_eq_smul]
  simpa only [one_smul] using! h

theorem strong (d : Weak A D) (c : Continuous D) (x : ℝ) : HasDerivAt A (D x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε p
  obtain ⟨r,q,k⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := x)) ε p
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) q] with h hh
  have b : x+h ∈ Metric.ball x r := by
    simpa [Metric.mem_ball,dist_eq_norm] using hh
  have z := variation (subtract d (D x)) (convex_ball x r) (Metric.mem_ball_self q) b p.le
    (fun t ht => by rw [← dist_eq_norm]; exact (k ht).le)
  erw [add_smul x h (D x),add_sub_cancel_left] at z
  refine le_trans (le_of_eq ?_) z
  congr 1
  abel

def velocity (v : ℝ) : Op := flow v - flow v * flow v

theorem differentiable (h : Weak flow velocity) (x : ℝ) :
    HasDerivAt flow (velocity x) x := by
  have b (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : ‖velocity t‖ ≤ 2 := by
    have k := HalfPhase.bound t
    have u := (norm_mul_le (flow t) (flow t)).trans
      (mul_le_of_le_one_left (norm_nonneg _) k)
    exact (norm_sub_le _ _).trans (by linarith)
  have c : Continuous flow := by
    apply continuous_iff_continuousAt.mpr
    intro y
    refine Metric.continuousAt_iff.mpr fun ε p => ⟨ε/2,half_pos p,?_⟩
    intro z a
    rw [dist_eq_norm] at a ⊢
    exact (variation h (convex_univ) (mem_univ _) (mem_univ _) (by norm_num) b).trans_lt
      (by linarith)
  exact strong h (c.sub (c.mul c)) x

/-- Vanishing of this defect gives the occupation identity without
differentiating the inverse or choosing a basis of generalized eigenvectors. -/
def defect (v : ℝ) : Op :=
  flow v * (1 + tilt v • half) - Real.exp v • half

theorem derivative (h : Weak flow velocity) (x : ℝ) :
    HasDerivAt defect ((1 - flow x) * defect x) x := by
  have e := Real.hasDerivAt_exp x
  have p : HasDerivAt (fun t => 1 + tilt t • half) (Real.exp x • half) x :=
    ((e.sub_const 1).smul_const half).const_add 1
  have a := ((differentiable h x).mul p).sub (e.smul_const half)
  have w : velocity x * (1 + tilt x • half) + flow x * (Real.exp x • half) -
      Real.exp x • half = (1 - flow x) * defect x := by
    unfold velocity defect
    rw [mul_sub (1-flow x),← mul_assoc (1-flow x),sub_mul 1,one_mul,sub_mul 1,one_mul]
    abel
  rw [← w]
  exact a

theorem vanish (h : Weak flow velocity) (v : ℝ) : defect v = 0 := by
  let B (t : ℝ) := defect (t*v)
  let D (t : ℝ) := v • ((1-flow (t*v)) * B t)
  have d (t : ℝ) : HasDerivAt B (D t) t := by
    have a : HasDerivAt (fun s => s*v) v t := by simpa using (hasDerivAt_id' t).mul_const v
    exact (derivative h (t*v)).scomp t a
  have c : Continuous B := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have i : B 0 = 0 := by
    have j : (0:ℝ) • half = 0 := zero_smul ℝ half
    simp [B,defect,HalfPhase.initial,tilt,j]
  have p (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) : ‖D t‖ ≤ (‖v‖*2)*‖B t‖ := by
    have y : ‖(1 : Op)‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one (fun f => by change ‖f‖ ≤ 1*‖f‖;rw [one_mul])
    have e : ‖1 - flow (t*v)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [HalfPhase.bound (t*v),y])
    unfold D
    erw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right e (norm_nonneg _))) (norm_nonneg _)
  have k := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right c.continuousOn
    (fun x _ => (d x).hasDerivWithinAt) i p 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [B,one_mul] using k

theorem occupation (h : Weak flow velocity) (v : ℝ) :
    HalfOccupation.occupation v = flow v - half := by
  have a := sub_eq_zero.mp (vanish h v)
  have j : 1 + tilt v = Real.exp v := by simp [tilt]
  rw [HalfOccupation.occupation,j,← a,ResolventPath.res,mul_assoc]
  erw [Ring.mul_inverse_cancel _ (PencilBound.invertible IntervalHalf.effect (TiltBound.domain v)),mul_one]

end Continuum.HalfFlow
