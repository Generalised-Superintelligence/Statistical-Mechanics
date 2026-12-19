module

public import Lattice.PulseSmall

/-!
# Uniform bounds for the two thermal profiles and their difference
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
namespace Lattice.PulseBounds

variable {a b a' b' t x y s r q K α : ℝ} {f : ℝ → ℝ}
variable {F G : ℝ → ℝ → ℝ} {w A B : ℝ}

structure Model (F : ℝ → ℝ → ℝ) (w q K : ℝ) : Prop where
  pos : 0 < q
  nonneg : 0 ≤ K
  cont : Continuous (fun v : ℝ × ℝ => F v.1 v.2)
  symm : ∀ s t, F t s = F s t
  small : ∀ s t, |s-t| ≤ 1 → |F s t| ≤ K*decay q s*(s-t)^2
  large : ∀ s t, |F s t-w*PulseKernel.jump s t| ≤ K*(decay q s + decay q t)

theorem reduce (h : Model F w q A) (hr : 0 < r) (j : r ≤ q) (c : A ≤ K) :
    Model F w r K := by
  have d := h.nonneg.trans c
  refine ⟨hr,d,h.cont,h.symm,fun s t v => (h.small s t v).trans ?_,
    fun s t => (h.large s t).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul c (PulseSlope.monotone j s) (Pulse.positive ..).le d) (sq_nonneg _)
  · exact mul_le_mul c (add_le_add (PulseSlope.monotone j s) (PulseSlope.monotone j t))
      (add_nonneg (Pulse.positive ..).le (Pulse.positive ..).le) d

theorem build (f : ℝ → ℝ) (h : Bound f q K) (hr : 0 < r) (hA : 0 ≤ A)
    (hs : ∀ s t, |s-t| ≤ 1 → |value f s t| ≤ A*decay r s*(s-t)^2) :
    ∃ p C, Model (value f) (U f 0 1) p C := by
  let p := min r (q/2)
  let C := max A (PulseContinuity.cost K q)
  have c : 0 ≤ C := hA.trans (le_max_left ..)
  refine ⟨p,C,lt_min hr (half_pos h.power.1),c,PulseKernel.continuous h,
    PulseKernel.reflect f,?_,?_⟩
  · intro s t v
    exact (hs s t v).trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left ..)
      (PulseSlope.monotone (min_le_left ..) s) (Pulse.positive ..).le c) (sq_nonneg _))
  · intro s t
    exact (PulseKernel.far h s t).trans (mul_le_mul (le_max_right ..)
      (add_le_add (PulseSlope.monotone (min_le_right ..) s)
        (PulseSlope.monotone (min_le_right ..) t))
      (add_nonneg (Pulse.positive ..).le (Pulse.positive ..).le) c)

theorem subtract (h : Model F w q A) (v : Model G 1 q B) :
    Model (fun s t => F s t-w*G s t) 0 q (A+|w| * B) := by
  refine ⟨h.pos,add_nonneg h.nonneg (mul_nonneg (abs_nonneg _) v.nonneg),
    h.cont.sub (v.cont.const_mul _),fun s t => ?_,?_,?_⟩
  · rw [h.symm s t,v.symm s t]
  · intro s t w
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    exact (add_le_add (h.small _ _ w)
      (mul_le_mul_of_nonneg_left (v.small _ _ w) (abs_nonneg _))).trans_eq (by ring)
  · intro s t
    have j := v.large s t
    rw [one_mul] at j
    rw [zero_mul,sub_zero,show F s t-w*G s t =
      (F s t-w*PulseKernel.jump s t) - w*(G s t-PulseKernel.jump s t) by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    exact (add_le_add (h.large s t)
      (mul_le_mul_of_nonneg_left j (abs_nonneg _))).trans_eq (by ring)

theorem entropy_model (hα : 0 < α) : ∃ r A, Model (value (entropy α)) (weight α) r A := by
  obtain ⟨q,K,u⟩ := PulseHolder.exists_entropy hα
  rw [← Pulse.ends hα]
  exact build _ u (lt_min hα zero_lt_one) (PulseSmall.cost_pos hα).le
    (fun _ _ => PulseSmall.quadratic hα)

theorem variance_model : ∃ r A, Model (value LayerTransfer.variance) 1 r A := by
  have v := build _ (PulseHolder.variance (by norm_num : (1/2:ℝ) ∈ Ioo 0 1))
    zero_lt_one (exp_pos 1).le (fun _ _ => PulseSmall.variance)
  norm_num [WarmBoundary.U_variance] at v
  exact v

theorem excess (hα : 0 < α) : ∃ r A, Model (remainder α) 0 r A := by
  obtain ⟨q,A,f⟩ := entropy_model hα
  obtain ⟨p,B,v⟩ := variance_model
  have j := lt_min f.pos v.pos
  exact ⟨_,_,subtract (reduce f j (min_le_left ..) le_rfl)
    (reduce v j (min_le_right ..) le_rfl)⟩

#print axioms excess

end Lattice.PulseBounds
