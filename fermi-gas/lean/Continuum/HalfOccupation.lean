module

public import Continuum.HalfResponse

/-!
# Centered spectral trace as the modified occupation of one half-line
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
open Continuum.HalfResponse (read W V J)
namespace Continuum.HalfOccupation

local notation "Γ" => (reference ℝ)
local notation "Op" => (Dom Γ →L[ℂ] Dom Γ)

def both (r : ℝ) := segment (-r) r

def occupation (v : ℝ) : Op :=
  ((1 + tilt v) • half) * res (tilt v • half) - half

def two (r v : ℝ) := weightOf (both r) Γ (occupation v)

theorem reflected (r : ℝ) {z : ℝ} (h : -1 < z) :
    weightOf (pos r) Γ (res (z • half)) = weightOf (neg r) Γ (res (z • (1-half))) := by
  have a := StrongSample.limit Γ (pos r) (fun s => SignedDuality.effect (segment 0 s) _)
    IntervalHalf.effect h IntervalHalf.strong
  have b := StrongSample.limit Γ (neg r) (fun s => SignedDuality.effect (segment (-s) 0) _)
    (ComplementSample.effect_complement IntervalHalf.effect) h IntervalHalf.reflected
  exact tendsto_nhds_unique_of_eventuallyEq a b (Eventually.of_forall fun s => by
    simpa only [zero_sub,neg_zero,sub_zero,pos,IntervalBalance.neg,sample] using
      IntervalMirror.mirror h 0 s 0 r 0)

theorem derivative (X : Window ℝ) (T : Op) :
    HasDerivAt (fun z : ℝ => weightOf X Γ (res (z • T))) (-weightOf X Γ T) 0 := by
  have a : HasDerivAt (fun t : ℝ => t • T) T 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const T
  have g : (0:ℝ) • T = 0 := zero_smul ℝ T
  have i : IsUnit (1 + (0:ℝ) • T) := by rw [g,add_zero]; exact isUnit_one
  simpa only [res,g,add_zero,Ring.inverse_one,one_mul,mul_one] using
    ResolventPath.line (weightOf X Γ) a i

theorem complementary (r : ℝ) :
    weightOf (pos r) Γ half = weightOf (neg r) Γ (1-half) := by
  have e : (fun z : ℝ => weightOf (pos r) Γ (res (z • half))) =ᶠ[𝓝 0]
      (fun z => weightOf (neg r) Γ (res (z • (1-half)))) := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with z h
    exact reflected r h
  exact neg_injective ((derivative (pos r) half).unique
    ((derivative (neg r) (1-half)).congr_of_eventuallyEq e))

theorem split {r : ℝ} (p : 0 < r) (T : Op) :
    weightOf (both r) Γ T = weightOf (neg r) Γ T + weightOf (pos r) Γ T := by
  have a : Band.union (neg r) (pos r) = both r := by
    apply IntervalTransport.ext
    ext x
    simp only [IntervalBalance.neg,pos,both,Band.union,IntervalShells.segment,mem_union,mem_Ico]
    grind
  have h : Disjoint (neg r).region (pos r).region := by
    simp only [IntervalBalance.neg,pos,IntervalShells.segment,Set.disjoint_left,mem_Ico]
    grind
  have i := SignedDuality.union _ _ Γ h
  rw [a] at i
  have j : TraceWeight.Represents (kernel Γ (both r)) (weightOf (both r) Γ) :=
    SignedDuality.represents _ _
  rw [i] at j
  rw [TraceWeight.unique j (TraceWeight.add (SignedDuality.represents (neg r) Γ)
    (SignedDuality.represents (pos r) Γ))]
  rfl

theorem baseline (X : Window ℝ) : read X 0 = weightOf X Γ 1 := by
  have g : (0:ℝ) • half = 0 := zero_smul ℝ half
  rw [HalfResponse.read,show tilt 0 = 0 by simp [tilt],g,res,add_zero,Ring.inverse_one]

theorem evaluate {r : ℝ} (p : 0 < r) (v : ℝ) :
    two r v = pair (W r) (V r) v := by
  by_cases h : tilt v = 0
  · have u := recover v
    rw [h,add_zero,Real.log_one] at u
    subst v
    have b : (0:ℝ) • half = 0 := zero_smul ℝ half
    rw [two,occupation,h,b,res,add_zero,add_zero,Ring.inverse_one,one_smul,mul_one,
      sub_self,map_zero,TiltBound.pair,V,sub_self,h,Complex.ofReal_zero,inv_zero,zero_mul,add_zero]
  have a : weightOf (both r) Γ half = read (neg r) 0 := by
    rw [split p,complementary,map_sub,baseline]
    abel
  have e : weightOf (both r) Γ (1 - res (tilt v • half)) =
      (read (neg r) 0 - read (neg r) v) + (read (pos r) 0 - read (pos r) v) := by
    rw [split p,map_sub,map_sub,baseline,baseline]
    rfl
  have eq : occupation v = ((1+tilt v)/tilt v) • (1 - res (tilt v • half)) - half :=
    ComplementSample.occupation_difference half IntervalHalf.effect (domain v) h
  rw [two,eq,map_sub,a]
  erw [ContinuousLinearMap.map_smul_of_tower (weightOf (both r) Γ) ((1+tilt v)/tilt v)]
  rw [e,TiltBound.pair,V,W,HalfResponse.at_zero]
  simp only [← Complex.coe_smul,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_one]
  have j := Complex.ofReal_ne_zero.mpr h
  field_simp
  ring

/-- Uniform power approximation of the centered finite-interval trace by
two copies of the modified half-line occupation, including zero field. -/
theorem estimate :
    ∃ k C : ℝ, 0 < k ∧ 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ v : ℝ,
      ‖J r v - (v:ℂ)*J r 1 - 2*(two r v - (v:ℂ)*two r 1)‖ ≤
        C*r^(-k)*size v^8 := by
  obtain ⟨k,C,p,c,b⟩ := HalfResponse.estimate
  refine ⟨k,C,p,c,?_⟩
  intro r l v
  rw [evaluate (zero_lt_one.trans_le l),evaluate (zero_lt_one.trans_le l)]
  exact b r l v

end Continuum.HalfOccupation
