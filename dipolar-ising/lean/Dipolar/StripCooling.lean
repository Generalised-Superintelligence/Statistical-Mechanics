module

public import Dipolar.HeatKernels
public import Dipolar.StripStep

/-!
# The small parameter in the area induction

Let the cost per support site grow linearly with inverse temperature.
All moment terms in the surface bound then grow at most quadratically
before multiplication by the geometric-series bound.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Dipolar.PlaneKernel Dipolar.HeatKernels
open Dipolar.BoundaryBudget (first mass)
open Dipolar.MarkPressure Dipolar.RestrictedPressure
open Thermal.FillingCode

namespace Dipolar.StripCooling

variable {a : ℝ} (p : 0 < a) (K : ℝ)

include p

theorem linear : Tendsto (fun β : ℝ => β*a) atTop atTop :=
  tendsto_id.atTop_mul_const p

theorem poly (n : ℕ) : Tendsto (fun β : ℝ => β^n * ratio K (β*a)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (linear p)).const_mul (64*K/a^n)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall (fun β => ?_))
  simp only [Function.comp_apply,ratio,mul_pow]
  field_simp

theorem rare : Tendsto (fun β : ℝ => ratio K (β*a)) atTop (𝓝 0) := by
  simpa using poly p K 0

theorem inverse : Tendsto (fun β : ℝ => (1 - ratio K (β*a))⁻¹) atTop (𝓝 1) := by
  have g := (rare p K).const_sub 1
  rw [sub_zero] at g
  simpa using g.inv₀ (by norm_num)

theorem weighted (n : ℕ) : Tendsto (fun β : ℝ => β^n * budget K (β*a)) atTop (𝓝 0) := by
  simpa only [budget,Thermal.ShapeSum.amount,ratio,mul_assoc,zero_mul] using
    (poly p K n).mul (inverse p K)

theorem small : Tendsto (fun β : ℝ => budget K (β*a)) atTop (𝓝 0) := by
  simpa using weighted p K 0

theorem first_order : Tendsto (fun β : ℝ => β * budget K (β*a)) atTop (𝓝 0) := by
  simpa using weighted p K 1

theorem exponential : ∀ᶠ β : ℝ in atTop, budget K (β*a) ≤ exp (-(β*(a/2))) := by
  have e := (rare (half_pos p) K).mul (inverse p K)
  rw [zero_mul] at e
  filter_upwards [e.eventually (gt_mem_nhds zero_lt_one)] with β h
  have d : budget K (β*a) =
      ratio K (β*(a/2)) * (1-ratio K (β*a))⁻¹ * exp (-(β*(a/2))) := by
    have z : exp (-(β*(a/2))) * exp (-(β*(a/2))) = exp (-(β*a)) := by
      rw [← exp_add]
      congr 1
      ring
    unfold budget Thermal.ShapeSum.amount ratio
    rw [← z]
    ring
  rw [d]
  exact mul_le_of_le_one_left (exp_pos _).le h.le

theorem affine (b c : ℝ) :
    Tendsto (fun β : ℝ => (b+β*c)*budget K (β*a)) atTop (𝓝 0) := by
  have t := ((small p K).const_mul b).add ((first_order p K).const_mul c)
  rw [mul_zero,mul_zero,add_zero] at t
  exact t.congr' (Eventually.of_forall (fun _ => by dsimp; ring))

theorem quadratic (b c : ℝ) :
    Tendsto (fun β : ℝ => (β*b + β^2*c)*budget K (β*a)) atTop (𝓝 0) := by
  have t := ((first_order p K).const_mul b).add ((weighted p K 2).const_mul c)
  rw [mul_zero,mul_zero,add_zero] at t
  exact t.congr' (Eventually.of_forall (fun _ => by dsimp; ring))

variable (j k : ℕ) (v r : Site → ℝ) (C G : ℝ)

theorem exterior :
    Tendsto (fun β => response j (atTemp β v) (atTemp β r) K (β*a)) atTop (𝓝 0) := by
  refine (quadratic p K (4*j*mass v + first r) (3*(BoundaryBudget.half (v+r))^2)).congr'
    (Eventually.of_forall (fun β => ?_))
  simp only [response,TwoMoments.coeff,HeatKernels.combine,HeatKernels.half,total,full]
  ring

def volume (v r : Site → ℝ) (C G β : ℝ) :=
  β*C + 2*G + mass (atTemp β v + atTemp β r)/2

theorem rate :
    Tendsto (fun β => HullSurface.rate (budget K (β*a))
      (response j (atTemp β v) (atTemp β r) K (β*a))) atTop (𝓝 0) := by
  simpa only [HullSurface.rate,mul_zero,add_zero] using
    ((small p K).const_mul 2).add ((exterior p K j v r).const_mul 8)

theorem cost :
    Tendsto (fun β => ShapePrice.cost K (volume v r C G β) (β*a)
      (response j (atTemp β v) (atTemp β r) K (β*a)) (mass (atTemp β v + atTemp β r)))
        atTop (𝓝 0) := by
  have h := (affine p K (2+2*G) (a+C+mass (v+r))).add
    ((rate p K j v r).mul (small p K))
  rw [zero_mul,add_zero] at h
  refine h.congr' (Eventually.of_forall fun β => ?_)
  simp only [ShapePrice.cost,volume,HeatKernels.combine,HeatKernels.total]
  ring

theorem toll :
    Tendsto (fun β => price j (atTemp β v) (atTemp β r) K (volume v r C G β) (β*a))
      atTop (𝓝 0) := by
  simpa only [price,HullSurface.bound,mul_zero,add_zero] using
    ((exterior p K j v r).const_mul 2).add
      (((cost p K j v r C G).add (rate p K j v r)).const_mul 18)

theorem boundary :
    Tendsto (fun β => surface j k (atTemp β v) (atTemp β r) K (volume v r C G β) (β*a))
      atTop (𝓝 0) := by
  have c := toll p K j v r C G
  simpa only [surface,mul_zero,add_zero] using
    (exterior p K j v r).add (c.add
      ((((small p K).const_mul 2).add (c.const_mul 4)).const_mul (4*k:ℝ)))

end Dipolar.StripCooling
