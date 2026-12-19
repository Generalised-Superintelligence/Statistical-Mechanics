module

public import Lattice.PulseContinuity

/-!
# Cancelling the jump between opposite sides of the Fermi level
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
namespace Lattice.PulseKernel

variable {a b a' b' t x y s r q K α : ℝ} {f : ℝ → ℝ}

def value (f : ℝ → ℝ) (s t : ℝ) := U f (p s) (p t)

def edge (s : ℝ) : ℝ := if s < 0 then 1 else 0

def jump (s t : ℝ) := (edge s - edge t)^2

theorem logistic (x : ℝ) : p x = sigmoid (-x) := by
  simp [p,sigmoid_def]

theorem unit (x : ℝ) : p x ∈ Icc (0:ℝ) 1 := by rw [logistic]; exact sigmoid_unit _

theorem continuous (h : Bound f q K) : Continuous (fun v : ℝ × ℝ => value f v.1 v.2) := by
  apply PulseContinuity.continuous h _ _ (fun v : ℝ × ℝ => unit v.1)
    (fun v : ℝ × ℝ => unit v.2) <;> simp_rw [logistic] <;> fun_prop

theorem reflect (f : ℝ → ℝ) (s t : ℝ) : value f t s = value f s t :=
  Pulse.reflect ..

theorem variance (s t : ℝ) : value LayerTransfer.variance s t = (p s - p t)^2 :=
  WarmBoundary.U_variance ..

theorem edge_unit (s : ℝ) : edge s ∈ Icc (0:ℝ) 1 := by unfold edge;split <;> simp

theorem edge_value (f : ℝ → ℝ) (s t : ℝ) :
    U f (edge s) (edge t) = U f 0 1 * jump s t := by
  unfold jump edge
  split <;> split <;> norm_num [Pulse.equal,Pulse.reflect f 0 1]

theorem edge_close (s : ℝ) : |p s-edge s| ≤ decay 1 s := by
  rw [logistic,edge]
  split
  next e =>
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (sigmoid_unit _).2)]
    simpa only [decay,abs_neg] using Pulse.near_one (neg_nonneg.mpr e.le)
  next e =>
    rw [sub_zero,abs_of_nonneg (sigmoid_unit _).1]
    simpa only [decay,abs_neg] using Pulse.near_zero (neg_nonpos.mpr (le_of_not_gt e))

theorem far (h : Bound f q K) (s t : ℝ) :
    |value f s t-U f 0 1*jump s t| ≤
      PulseContinuity.cost K q*(decay (q/2) s + decay (q/2) t) := by
  let r := min |s| |t|
  have n : 0 ≤ r := le_min (abs_nonneg _) (abs_nonneg _)
  have k (x : ℝ) (hx : r ≤ |x|) : |p x-edge x| ≤ decay 1 r := by
    apply (edge_close x).trans
    rw [decay,decay,abs_of_nonneg n]
    exact exp_le_exp.mpr (by linarith)
  rw [← edge_value,value]
  apply (PulseContinuity.close h (unit s) (unit t) (edge_unit s) (edge_unit t)
    (k s (min_le_left ..)) (k t (min_le_right ..))).trans
  apply mul_le_mul_of_nonneg_left _ (PulseContinuity.nonneg h.nonneg q)
  rw [decay,abs_of_nonneg n]
  rcases le_total |s| |t| with u|u
  · rw [show r = |s| from min_eq_left u]
    exact le_add_of_nonneg_right (Pulse.positive ..).le
  · rw [show r = |t| from min_eq_right u]
    exact le_add_of_nonneg_left (Pulse.positive ..).le

def remainder (α s t : ℝ) := value (entropy α) s t - weight α * value LayerTransfer.variance s t

theorem symmetric (α s t : ℝ) : remainder α t s = remainder α s t := by
  rw [remainder,remainder,reflect _ s t,reflect _ s t]

theorem cancellation (hα : 0 < α) (h : Bound (entropy α) q K) (s t : ℝ) :
    |remainder α s t| ≤ (PulseContinuity.cost K q + |weight α| * PulseContinuity.cost 1 q)*
      (decay (q/2) s + decay (q/2) t) := by
  have a := far h s t
  have b := far (PulseHolder.variance h.power) s t
  rw [Pulse.ends hα] at a
  rw [WarmBoundary.U_variance] at b
  norm_num at b
  rw [show remainder α s t = (value (entropy α) s t-weight α*jump s t) -
    weight α*(value LayerTransfer.variance s t-jump s t) by unfold remainder;ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,add_mul,mul_assoc |weight α|]
  exact add_le_add a (mul_le_mul_of_nonneg_left b (abs_nonneg _))

#print axioms cancellation

end Lattice.PulseKernel
