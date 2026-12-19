module

public import Continuum.TiltBound
public import Continuum.IntervalHalf
public import Continuum.StrongSample
public import Continuum.ComplementSample

/-!
# Local traces of the half-line resolvent and reflection in the endpoint
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Classical
open Continuum.Band (Window Dom kernel)
open Continuum.IntervalShells (segment)
open Continuum.RoundWindow (reference)
open Continuum.IntervalBalance (core pos neg gain loss interiorPart exteriorPart)
open Continuum.IntervalSteps (radius)
open Continuum.IntervalTransport (sample)
open Continuum.SignedDuality (weightOf)
open Continuum.ResolventPath (res)
open Continuum.IntervalHalf (half)
open Continuum.TiltBound (tilt size pair error domain recover)
open Continuum.IntervalResponse (shift centered)
namespace Continuum.HalfResponse

def read (X : Window ℝ) (v : ℝ) :=
  weightOf X (reference ℝ) (res (tilt v • half))

def W (r v : ℝ) := (1+tilt v) • read (pos r) v - read (pos r) 0

def V (r v : ℝ) := read (neg r) 0 - read (neg r) v

def J (r v : ℝ) := (shift r (tilt v) : ℂ)

theorem local_limit (X : Window ℝ) (v : ℝ) :
    Tendsto (fun s : ℝ => sample (segment 0 s) X (reference ℝ) (tilt v))
      atTop (𝓝 (read X v)) :=
  StrongSample.limit (reference ℝ) X (fun s => SignedDuality.effect (segment 0 s) _)
    IntervalHalf.effect (domain v) IntervalHalf.strong

theorem reflection (r v : ℝ) :
    (1+tilt (-v)) • read (pos r) (-v) = read (neg r) v := by
  have h := StrongSample.limit (reference ℝ) (neg r)
    (fun s => SignedDuality.effect (segment (-s) 0) _)
    (ComplementSample.effect_complement IntervalHalf.effect) (domain (-v)) IntervalHalf.reflected
  have e := tendsto_nhds_unique_of_eventuallyEq (local_limit (pos r) (-v)) h
    (Eventually.of_forall fun s => by
      simpa only [zero_sub,neg_zero,sub_zero,pos,IntervalBalance.neg,sample] using
        IntervalMirror.mirror (domain (-v)) 0 s 0 r 0)
  rw [e]
  exact ComplementSample.identity _ _ _ IntervalHalf.effect v

theorem at_zero (r : ℝ) : read (pos r) 0 = read (neg r) 0 := by
  simpa [tilt] using reflection r 0

theorem opposite (r v : ℝ) : W r (-v) = - V r v := by
  rw [W,V,reflection,at_zero,neg_sub]

theorem opposite' (r v : ℝ) : V r (-v) = - W r v := by
  simpa using congrArg Neg.neg (opposite r (-v)).symm

variable {r : ℝ}

theorem expanding (p : 0 < r) : Tendsto (fun j => 2*radius r j) atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop p)

theorem positive_limit (p : 0 < r) (v : ℝ) :
    Tendsto (fun j => gain (core (radius r j)) (pos r) (tilt v)) atTop (𝓝 (W r v)) := by
  have a := (local_limit (pos r) v).comp (expanding p)
  have b := (local_limit (pos r) 0).comp (expanding p)
  have k := (a.const_smul (1+tilt v)).sub b
  simpa only [Function.comp_apply,show tilt 0 = 0 by simp [tilt],gain,core,W] using k

theorem negative_limit (p : 0 < r) (v : ℝ) :
    Tendsto (fun j => loss (core (radius r j)) (neg r) (tilt v)) atTop (𝓝 (V r v)) := by
  have a := (local_limit (neg r) v).comp (expanding p)
  have b := (local_limit (neg r) 0).comp (expanding p)
  simpa only [Function.comp_apply,show tilt 0 = 0 by simp [tilt],loss,core,V] using b.sub a

theorem estimates :
    ∃ k A : ℝ, 0 < k ∧ 0 ≤ A ∧ ∀ r : ℝ, 1 ≤ r → ∀ v : ℝ,
      ‖error (J r) (W r) v‖ ≤ 2*(A*r^(-k))*RemoteInterval.budget (tilt v) 1 ∧
      ‖error (J r) (V r) v‖ ≤ 4*(A*r^(-k))*RemoteInterval.budget (tilt v) 0 := by
  obtain ⟨k,A,c,d,g⟩ := IntervalResponse.localization
  refine ⟨k,A,c,d,?_⟩
  intro r l v
  have p := zero_lt_one.trans_le l
  obtain ⟨x,y,i,j,a,b⟩ := g r l (tilt v) (domain v)
  have w : x = W r v - v • W r 1 := by
    apply tendsto_nhds_unique i
    unfold interiorPart IntervalBalance.center
    simp only [recover]
    exact (positive_limit p v).sub ((positive_limit p 1).const_smul v)
  have q : y = V r v - v • V r 1 := by
    apply tendsto_nhds_unique j
    unfold exteriorPart IntervalBalance.center
    simp only [recover]
    exact (negative_limit p v).sub ((negative_limit p 1).const_smul v)
  have s : centered r (tilt v) = J r v - v • J r 1 := by
    rw [centered,IntervalBalance.center,recover]
    rfl
  rw [w,s,← two_mul,mul_assoc 2 A] at a
  rw [q,s,← two_mul,mul_assoc 4 A] at b
  simp only [TiltBound.error,← smul_eq_mul,Complex.coe_smul] at *
  exact ⟨a,b⟩

theorem estimate :
    ∃ k C : ℝ, 0 < k ∧ 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ v : ℝ,
      ‖error (J r) (pair (W r) (V r)) v‖ ≤ C*r^(-k)*size v^8 := by
  obtain ⟨k,A,c,d,g⟩ := estimates
  have a := TiltBound.charge_pos
  refine ⟨k,TiltBound.charge*A,c,by positivity,?_⟩
  intro r l v
  have p := zero_lt_one.trans_le l
  rw [mul_assoc TiltBound.charge A]
  exact TiltBound.combine (J r) (W r) (V r) (opposite r 1) (opposite' r 1)
    (by positivity) (fun s => (g r l s).1) (fun s => (g r l s).2) v

end Continuum.HalfResponse
