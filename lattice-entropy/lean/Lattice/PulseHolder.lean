module

public import Lattice.Pulse

/-!
# Uniform bounds for the interpolation gap on the entire spectral interval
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
namespace Lattice.PulseHolder

variable {a b a' b' t x y s r q K α : ℝ} {f : ℝ → ℝ}

structure Bound (f : ℝ → ℝ) (q K : ℝ) : Prop where
  power : q ∈ Ioo (0:ℝ) 1
  nonneg : 0 ≤ K
  control : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, |f a-f b| ≤ K*|a-b|^q

theorem exists_entropy (h : 0 < α) : ∃ q K, Bound (entropy α) q K := by
  obtain ⟨q,hq,K,hK,u⟩ := Continuum.EntropyBudget.control h
  exact ⟨q,K,hq,hK,fun _ ha _ hb => FlowRelative.scalar_bound_of_control h hq u ha hb⟩

theorem diameter (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : |a-b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

theorem variance (hq : q ∈ Ioo (0:ℝ) 1) : Bound LayerTransfer.variance q 1 := by
  refine ⟨hq,zero_le_one,?_⟩
  intro a ha b hb
  have u : |1-a-b| ≤ 1 := abs_le.mpr
    ⟨by linarith [ha.2,hb.2],by linarith [ha.1,hb.1]⟩
  rw [one_mul,show LayerTransfer.variance a - LayerTransfer.variance b = (a-b)*(1-a-b) by
    unfold LayerTransfer.variance;ring,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) u).trans ?_
  rcases (abs_nonneg (a-b)).eq_or_lt with z|p
  · rw [← z];positivity
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge p (diameter ha hb) hq.2.le

theorem half (h : Bound f q K) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    {z : ℝ} (d : z ≤ 0) : |spike f a b z| ≤ 2*K*decay q z := by
  have t := interior z
  have v : sigmoid z ∈ Icc (0:ℝ) 1 := ⟨t.1.le,t.2.le⟩
  have w := WarmU.blend_mem ha hb v
  have k := h.nonneg
  have u := h.power
  have low : |spike f a b z| ≤ 2*K*(sigmoid z)^q := by
    have j := h.control _ w _ ha
    rw [show blend a b (sigmoid z)-a = sigmoid z*(b-a) by unfold blend;ring,
      abs_mul,abs_of_nonneg v.1] at j
    have m : |f a-f b| ≤ K := (h.control _ ha _ hb).trans
      (mul_le_of_le_one_right k (Real.rpow_le_one (abs_nonneg _) (diameter ha hb) u.1.le))
    have y : sigmoid z ≤ (sigmoid z)^q := by
      simpa using Real.rpow_le_rpow_of_exponent_ge t.1 v.2 u.2.le
    have e : |f (blend a b (sigmoid z))-f a| ≤ K*(sigmoid z)^q :=
      j.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity [t.1])
        (mul_le_of_le_one_right v.1 (diameter hb ha)) u.1.le) k)
    rw [spike,show f (blend a b (sigmoid z))-(1-sigmoid z)*f a-sigmoid z*f b =
      f (blend a b (sigmoid z))-f a+sigmoid z*(f a-f b) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg v.1]
    exact (add_le_add e (mul_le_mul y m (abs_nonneg _) (by positivity [t.1]))).trans_eq (by ring)
  exact low.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow v.1
    (Pulse.near_zero d) u.1.le) (by positivity)).trans_eq (by rw [Pulse.power]))

theorem bound (h : Bound f q K) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (z : ℝ) : |spike f a b z| ≤ 2*K*decay q z := by
  rcases le_total z 0 with d | d
  · exact half h ha hb d
  have eq : spike f a b z = spike f b a (-z) := by
    simp only [spike,sigmoid_neg,sub_sub_cancel]
    rw [show blend b a (1-sigmoid z) = blend a b (sigmoid z) by unfold blend;ring]
    ring
  rw [eq]
  simpa only [decay,abs_neg] using half h hb ha (neg_nonpos.mpr d)

#print axioms bound

end Lattice.PulseHolder
