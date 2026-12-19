module

public import Lattice.PulseSlope

/-!
# A quadratic Jensen gap between nearby thermal energies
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
namespace Lattice.PulseSecant

variable {a b a' b' t x y s r q K α : ℝ} {f : ℝ → ℝ}

theorem distance (hx : x ∈ uIcc s t) (hy : y ∈ uIcc s t) : |x-y| ≤ |s-t| := by
  rcases le_total s t with p|p
  · rw [uIcc_of_le p] at hx hy
    rw [abs_of_nonpos (sub_nonpos.mpr p),abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · rw [uIcc_of_ge p] at hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr p),abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem secant (h : ∀ x ∈ uIcc a b, DifferentiableAt ℝ f x) :
    ∃ x ∈ uIcc a b, f b-f a = deriv f x * (b-a) := by
  have step {a b : ℝ} (p : a < b) (v : ∀ x ∈ uIcc a b, DifferentiableAt ℝ f x) :
      ∃ x ∈ uIcc a b, f b-f a = deriv f x*(b-a) := by
    rw [uIcc_of_le p.le] at v ⊢
    obtain ⟨x,hx,k⟩ := exists_deriv_eq_slope f p
      (fun x hx => (v x hx).continuousAt.continuousWithinAt)
      (fun x hx => (v x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
    exact ⟨x,Ioo_subset_Icc_self hx,((eq_div_iff (sub_ne_zero.mpr p.ne')).mp k).symm⟩
  rcases lt_trichotomy a b with p|p|p
  · exact step p h
  · subst b;exact ⟨a,left_mem_uIcc,by simp⟩
  · rw [uIcc_comm] at h ⊢
    obtain ⟨x,hx,e⟩ := step p h
    exact ⟨x,hx,by rw [← neg_sub (f a),e,← mul_neg,neg_sub]⟩

theorem squeeze (h : |x-y| ≤ 1) : sigmoid x ≤ exp 1*sigmoid y := by
  have e := (abs_le.mp h).2
  rw [sigmoid_def,sigmoid_def,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  rw [add_mul,one_mul,mul_comm (exp (-x)),← exp_add]
  have p : exp (-y) ≤ exp (1 + -x) := exp_le_exp.mpr (by linarith)
  linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]

theorem density_close (h : |x-y| ≤ 1) : density x ≤ exp 2*density y := by
  have n : |(-x)-(-y)| ≤ 1 := by rw [neg_sub_neg,abs_sub_comm];exact h
  have v := mul_le_mul (squeeze h) (squeeze n) (sigmoid_nonneg _) (mul_nonneg (exp_nonneg _) (sigmoid_nonneg _))
  simp only [sigmoid_neg] at v
  rw [density,density,show (2:ℝ) = 1+1 by norm_num,exp_add]
  exact v.trans_eq (by ring)

theorem decay_close (hq : 0 < q) (h : |x-y| ≤ 1) :
    decay q x ≤ exp q*decay q y := by
  rw [decay,decay,← exp_add,exp_le_exp]
  have v : |y| ≤ |x|+1 := by
    have n := abs_add_le x (y-x)
    rw [add_sub_cancel,abs_sub_comm y] at n
    linarith
  nlinarith

theorem gap (hf : ∀ x ∈ uIcc a b, DifferentiableAt ℝ f x) {k : ℝ}
    (v : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, |deriv f x-deriv f y| * |b-a| ≤ k)
    (z : ℝ) : |spike f a b z| ≤ density z*k := by
  let t := sigmoid z
  let c := blend a b t
  have u : c ∈ uIcc a b :=
    WarmU.blend_mem (u:=min a b) (v:=max a b) left_mem_uIcc right_mem_uIcc (sigmoid_unit z)
  have i := uIcc_subset_uIcc left_mem_uIcc u
  have j := uIcc_subset_uIcc u right_mem_uIcc
  obtain ⟨x,hx,l⟩ := secant (fun x h => hf x (i h))
  obtain ⟨y,hy,r⟩ := secant (fun y h => hf y (j h))
  have e : spike f a b z = density z * ((deriv f x-deriv f y)*(b-a)) := by
    have n : spike f a b z = (1-t)*(f c-f a)-t*(f b-f c) := by
      unfold spike c t;ring
    rw [n,l,r,density]
    unfold c t blend
    ring
  rw [e,abs_mul,abs_of_pos (mass_pos z),abs_mul]
  exact mul_le_mul_of_nonneg_left (v x (i hx) y (j hy)) (mass_pos z).le

#print axioms gap

theorem average (hf : ∀ x ∈ uIcc a b, DifferentiableAt ℝ f x) {k : ℝ}
    (v : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, |deriv f x-deriv f y| * |b-a| ≤ k) :
    |U f a b| ≤ k := by
  rw [Pulse.representation,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (Continuum.LogisticCoordinate.mass.1.mul_const k) ?_).trans_eq ?_
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    exact gap hf v z
  · rw [integral_mul_const,Continuum.LogisticCoordinate.mass.2,one_mul]

theorem chord (s t : ℝ) :
    ∃ z ∈ uIcc s t, |sigmoid t-sigmoid s| = density z*|s-t| := by
  obtain ⟨z,hz,e⟩ := secant (f:=sigmoid) (a:=s) (b:=t)
    (fun x _ => (hasDerivAt_sigmoid x).differentiableAt)
  have q : deriv sigmoid z = density z := (hasDerivAt_sigmoid z).deriv
  exact ⟨z,hz,by rw [e,q,abs_mul,abs_of_pos (mass_pos z),abs_sub_comm t]⟩

#print axioms average

end Lattice.PulseSecant
