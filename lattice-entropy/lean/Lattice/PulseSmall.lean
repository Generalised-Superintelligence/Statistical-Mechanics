module

public import Lattice.PulseSecant

/-!
# Quadratic vanishing at matching energies, with integrable decay
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.WarmU (blend U integrand)
open Lattice.FlowLogistic (p)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Continuum.LogisticLaw (density)
open Continuum.RenyiMean (interior)
open Lattice.Pulse (spike decay)
open Lattice.PulseHolder (Bound)
open Lattice.PulseContinuity (sigmoid_unit)
open Continuum.ChordEntropy (slope density_bound density_derivative slope_derivative
  slope_bound_other)
open Lattice.PulseSlope (mass_pos price rate grad)
open Lattice.PulseSecant (secant chord density_close decay_close)
open Lattice.PulseKernel (value remainder)
namespace Lattice.PulseSmall

variable {a b a' b' t x y s r q K α : ℝ} {f : ℝ → ℝ}

def cost (α : ℝ) := exp 2 * price α * exp (rate α)

theorem cost_pos (hα : 0 < α) : 0 < cost α := by
  unfold cost
  positivity [PulseSlope.price_pos hα]

theorem product (hα : 0 < α) (v : |s-t| ≤ 1)
    {z u : ℝ} (hz : z ∈ uIcc s t) (hu : u ∈ uIcc s t) :
    |deriv (grad α) u| * density z ≤ cost α * decay (rate α) s := by
  obtain ⟨w,j,h⟩ := PulseSlope.weighted hα u
  have q : 0 < rate α := lt_min hα zero_lt_one
  have e := (PulseSecant.distance hz hu).trans v
  have r := (PulseSecant.distance hu (left_mem_uIcc (a:=s) (b:=t))).trans v
  rw [j.deriv]
  calc
    _ ≤ |w| * (exp 2*density u) :=
      mul_le_mul_of_nonneg_left (density_close e) (abs_nonneg _)
    _ = exp 2*(|w| * density u) := by ring
    _ ≤ exp 2*(price α * decay (rate α) u) := mul_le_mul_of_nonneg_left h (exp_nonneg _)
    _ ≤ exp 2*(price α * (exp (rate α)*decay (rate α) s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (decay_close q r)
        (PulseSlope.price_pos hα).le) (exp_nonneg _)
    _ = _ := by unfold cost;ring

theorem oscillation (hα : 0 < α) (v : |s-t| ≤ 1)
    (hx : x ∈ uIcc (sigmoid s) (sigmoid t)) (hy : y ∈ uIcc (sigmoid s) (sigmoid t)) :
    |deriv (entropy α) x-deriv (entropy α) y| * |sigmoid t-sigmoid s| ≤
      cost α * decay (rate α) s * (s-t)^2 := by
  have range := intermediate_value_uIcc
    (show ContinuousOn sigmoid (uIcc s t) from continuous_sigmoid.continuousOn)
  obtain ⟨l,hl,rfl⟩ := range hx
  obtain ⟨r,hr,rfl⟩ := range hy
  obtain ⟨z,hz,c⟩ := chord s t
  obtain ⟨u,hu,j⟩ := secant (f:=grad α) (a:=r) (b:=l)
    (fun a _ => (PulseSlope.weighted hα a).choose_spec.1.differentiableAt)
  have m := product hα v hz (uIcc_subset_uIcc hr hl hu)
  have d := PulseSecant.distance hl hr
  change |grad α l-grad α r| * |sigmoid t-sigmoid s| ≤ _
  rw [j,c,abs_mul]
  calc
    _ = (|deriv (grad α) u| * density z) * (|l-r| * |s-t|) := by ring
    _ ≤ cost α * decay (rate α) s * (|s-t| * |s-t|) :=
      mul_le_mul m (mul_le_mul_of_nonneg_right d (abs_nonneg _)) (by positivity)
        (mul_nonneg (cost_pos hα).le (Pulse.positive ..).le)
    _ = _ := by rw [← sq,sq_abs]

theorem quadratic (hα : 0 < α) (v : |s-t| ≤ 1) :
    |value (entropy α) s t| ≤ cost α * decay (rate α) s * (s-t)^2 := by
  have h : |(-s)-(-t)| ≤ 1 := by rw [neg_sub_neg,abs_sub_comm];exact v
  rw [value,PulseKernel.logistic,PulseKernel.logistic]
  have j : ∀ x ∈ uIcc (sigmoid (-s)) (sigmoid (-t)), DifferentiableAt ℝ (entropy α) x := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := intermediate_value_uIcc continuous_sigmoid.continuousOn hx
    exact Continuum.TestDerivative.entropy (interior _) α
  refine (PulseSecant.average j (fun _ hx _ hy => oscillation hα h hx hy)).trans_eq ?_
  rw [decay,decay,abs_neg,neg_sub_neg,sub_sq_comm]

theorem variance (v : |s-t| ≤ 1) :
    |value LayerTransfer.variance s t| ≤ exp 1 * decay 1 s * (s-t)^2 := by
  obtain ⟨z,hz,c⟩ := chord (-s) (-t)
  have u : |z-(-s)| ≤ 1 := (PulseSecant.distance hz left_mem_uIcc).trans (by
    rw [neg_sub_neg,abs_sub_comm];exact v)
  have m := (PulseSlope.mass z).trans (decay_close zero_lt_one u)
  rw [decay,abs_neg] at m
  rw [PulseKernel.variance,abs_pow,PulseKernel.logistic,PulseKernel.logistic,abs_sub_comm,c,
    mul_pow,neg_sub_neg,sq_abs,sub_sq_comm t]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (sq_le (mass_pos z).le ((PulseSlope.mass z).trans (Pulse.le_one zero_le_one _))).trans m

#print axioms quadratic
#print axioms variance

end Lattice.PulseSmall
