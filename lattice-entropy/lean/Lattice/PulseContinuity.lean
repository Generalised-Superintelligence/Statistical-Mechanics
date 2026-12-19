module

public import Lattice.PulseHolder

/-!
# Continuity of the boundary functional and control of its endpoint error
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
namespace Lattice.PulseContinuity

variable {a b a' b' t x y s r q K α : ℝ} {f : ℝ → ℝ}

theorem continuous_on (h : Bound f q K) : ContinuousOn f (Icc (0:ℝ) 1) := by
  intro x hx
  have t : Tendsto (fun y : ℝ => |y-x|) (𝓝[Icc (0:ℝ) 1] x) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Icc (0:ℝ) 1)
      (show Tendsto (fun y : ℝ => y) (𝓝 x) (𝓝 x) from tendsto_id)).sub_const x).abs
  have j := ((Real.continuousAt_rpow_const 0 q (Or.inr h.power.1.le)).tendsto.comp t).const_mul K
  rw [Real.zero_rpow h.power.1.ne',mul_zero] at j
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ j
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_eq_abs]
  exact h.control y hy x hx

theorem sigmoid_unit (z : ℝ) : sigmoid z ∈ Icc (0:ℝ) 1 :=
  ⟨(interior z).1.le,(interior z).2.le⟩

theorem spike_integrable (h : Bound f q K) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) : Integrable (spike f a b) := by
  have c := (continuous_on h).comp_continuous
    (show Continuous fun z : ℝ => blend a b (sigmoid z) by unfold blend;fun_prop)
    (fun z => WarmU.blend_mem ha hb (sigmoid_unit z))
  have j : Continuous (spike f a b) := by
    simp only [Function.comp_def] at c
    exact (c.sub (show Continuous fun z : ℝ => (1-sigmoid z)*f a by fun_prop)).sub
      (show Continuous fun z : ℝ => sigmoid z*f b by fun_prop)
  refine ((Pulse.integrable h.power.1).const_mul (2*K)).mono' j.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact PulseHolder.bound h ha hb z

theorem continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (h : Bound f q K) {a b : X → ℝ} (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ x, a x ∈ Icc (0:ℝ) 1) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1) :
    Continuous (fun x => U f (a x) (b x)) := by
  simp_rw [Pulse.representation]
  refine continuous_of_dominated (F:=fun x => spike f (a x) (b x))
    (fun x => (spike_integrable h (ha x) (hb x)).aestronglyMeasurable)
    (fun x => ae_of_all _ fun z => ?_) ((Pulse.integrable h.power.1).const_mul (2*K))
    (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs]
    exact PulseHolder.bound h (ha x) (hb x) z
  · have c := continuous_on h
    have w := c.comp_continuous
      (show Continuous fun x => blend (a x) (b x) (sigmoid z) by unfold blend;fun_prop)
      (fun x => WarmU.blend_mem (ha x) (hb x) (sigmoid_unit z))
    have u := c.comp_continuous ca ha
    have v := c.comp_continuous cb hb
    simp only [Function.comp_def] at u v w
    exact (w.sub (u.const_mul (1-sigmoid z))).sub (v.const_mul (sigmoid z))

theorem merge (hq : 0 < q) (z r : ℝ) :
    min (decay q z) (decay q r) ≤ decay (q/2) z * decay (q/2) r := by
  unfold decay
  rw [← exp_add]
  rcases le_total |z| |r| with t|t
  · exact min_le_of_right_le (exp_le_exp.mpr (by nlinarith))
  · exact min_le_of_left_le (exp_le_exp.mpr (by nlinarith))

theorem compare (h : Bound f q K) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ha' : a' ∈ Icc (0:ℝ) 1) (hb' : b' ∈ Icc (0:ℝ) 1)
    (l : |a-a'| ≤ decay 1 r) (u : |b-b'| ≤ decay 1 r) (z : ℝ) :
    |spike f a b z - spike f a' b' z| ≤ 4*K*decay q r := by
  let t := sigmoid z
  have i : t ∈ Icc (0:ℝ) 1 := sigmoid_unit z
  have s := sub_nonneg.mpr i.2
  have k := h.nonneg
  have e : |blend a b t-blend a' b' t| ≤ decay 1 r := by
    rw [show blend a b t-blend a' b' t = (1-t)*(a-a')+t*(b-b') by unfold blend;ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg s,abs_of_nonneg i.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left l s)
      (mul_le_mul_of_nonneg_left u i.1)).trans_eq (by ring)
  have g {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
      (b : |x-y| ≤ decay 1 r) : |f x-f y| ≤ K*decay q r :=
    (h.control x hx y hy).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) b h.power.1.le) k).trans_eq (by rw [Pulse.power]))
  rw [show spike f a b z - spike f a' b' z = f (blend a b t) - f (blend a' b' t) -
    (1-t)*(f a-f a') - t*(f b-f b') by unfold spike t;ring]
  refine (abs_sub ..).trans ((add_le_add (abs_sub ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg s,abs_of_nonneg i.1]
  refine (add_le_add (add_le_add (g (WarmU.blend_mem ha hb i) (WarmU.blend_mem ha' hb' i) e)
    (mul_le_mul_of_nonneg_left (g ha ha' l) s)) (mul_le_mul_of_nonneg_left (g hb hb' u) i.1)).trans ?_
  nlinarith [mul_nonneg k (Pulse.positive q r).le]

#print axioms continuous
#print axioms compare

def cost (K q : ℝ) := 4*K*(∫ z, decay (q/2) z)

theorem nonneg (hK : 0 ≤ K) (q : ℝ) : 0 ≤ cost K q :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => (Pulse.positive ..).le)

theorem close (h : Bound f q K) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ha' : a' ∈ Icc (0:ℝ) 1) (hb' : b' ∈ Icc (0:ℝ) 1)
    (l : |a-a'| ≤ decay 1 r) (u : |b-b'| ≤ decay 1 r) :
    |U f a b - U f a' b'| ≤ cost K q*decay (q/2) r := by
  have k := h.nonneg
  have v := (Pulse.integrable (half_pos h.power.1)).const_mul (4*K)
  rw [Pulse.representation,Pulse.representation,
    ← integral_sub (spike_integrable h ha hb) (spike_integrable h ha' hb'),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (v.mul_const (decay (q/2) r)) ?_).trans_eq ?_
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    have t := compare h ha hb ha' hb' l u z
    have m := (abs_sub (spike f a b z) (spike f a' b' z)).trans
      ((add_le_add (PulseHolder.bound h ha hb z) (PulseHolder.bound h ha' hb' z)).trans_eq
        (show 2*K*decay q z + 2*K*decay q z = 4*K*decay q z by ring))
    change _ ≤ 4*K*decay (q/2) z*decay (q/2) r
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (merge h.power.1 z r)
      (show 0 ≤ 4*K by positivity))
    rcases le_total (decay q z) (decay q r) with e|e
    · rw [min_eq_left e];exact m
    · rw [min_eq_right e];exact t
  · rw [integral_mul_const,integral_const_mul]
    rfl

#print axioms close

end Lattice.PulseContinuity
