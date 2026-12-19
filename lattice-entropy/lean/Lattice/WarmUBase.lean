module

public import Lattice.WarmApprox
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The scalar two-point functional and quadratic control
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace Lattice.WarmU

def blend (a b t : ℝ) : ℝ := (1-t)*a+t*b

def integrand (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  (f (blend a b t) - (1-t)*f a - t*f b)/(t*(1-t))

def U (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, integrand f a b t

def TaylorBound (f : ℝ → ℝ) (u v ε : ℝ) : Prop :=
  ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
    |(f y-f x)-deriv f x*(y-x)| ≤ ε*(y-x)^2

theorem blend_mem {u v a b t : ℝ} (ha : a ∈ Icc u v) (hb : b ∈ Icc u v)
    (ht : t ∈ Icc (0:ℝ) 1) : blend a b t ∈ Icc u v :=
  (convex_Icc u v) ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem point_bound {f : ℝ → ℝ} {u v ε a b t : ℝ} (hε : 0 ≤ ε)
    (h : TaylorBound f u v ε) (ha : a ∈ Icc u v) (hb : b ∈ Icc u v)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |integrand f a b t| ≤ ε*(a-b)^2 := by
  let c := blend a b t
  have hc : c ∈ Icc u v := blend_mem ha hb ht
  let A := f a-f c-deriv f c*(a-c)
  let B := f b-f c-deriv f c*(b-c)
  have hA : |A| ≤ ε*(a-c)^2 := h c hc a ha
  have hB : |B| ≤ ε*(b-c)^2 := h c hc b hb
  have e : f c-(1-t)*f a-t*f b = -((1-t)*A+t*B) := by
    dsimp only [A,B,c,blend]
    ring
  have t₁ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have th : 0 ≤ t*(1-t) := mul_nonneg ht.1 t₁
  by_cases z : t*(1-t) = 0
  · simp only [integrand,z,div_zero,abs_zero]
    positivity
  have th' : 0 < t*(1-t) := lt_of_le_of_ne th (Ne.symm z)
  rw [integrand,show blend a b t = c from rfl,e,abs_div,abs_neg,abs_of_pos th']
  apply (div_le_iff₀ th').mpr
  calc
    _ ≤ |(1-t)*A|+|t*B| := abs_add_le _ _
    _ = (1-t)*|A|+t*|B| := by rw [abs_mul,abs_mul,abs_of_nonneg t₁,abs_of_nonneg ht.1]
    _ ≤ (1-t)*(ε*(a-c)^2)+t*(ε*(b-c)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hA t₁) (mul_le_mul_of_nonneg_left hB ht.1)
    _ = _ := by dsimp [c,blend]; ring

theorem bound {f : ℝ → ℝ} {u v ε a b : ℝ} (hε : 0 ≤ ε)
    (h : TaylorBound f u v ε) (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) :
    |U f a b| ≤ ε*(a-b)^2 := by
  have e := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (f:=integrand f a b) (C:=ε*(a-b)^2) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      simpa only [Real.norm_eq_abs] using point_bound hε h ha hb (Ioc_subset_Icc_self ht))
  simpa only [U,Real.norm_eq_abs,sub_zero,abs_one,mul_one] using e

theorem integrable_of_taylor {f : ℝ → ℝ} {u v ε a b : ℝ} (hε : 0 ≤ ε)
    (hc : ContinuousOn f (Icc u v)) (h : TaylorBound f u v ε)
    (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) :
    IntervalIntegrable (integrand f a b) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have c : Continuous (blend a b) := by unfold blend; fun_prop
  have hf : ContinuousOn (fun t => f (blend a b t)) (Icc (0:ℝ) 1) :=
    hc.comp c.continuousOn (fun t ht => blend_mem ha hb ht)
  have hnum : ContinuousOn (fun t => f (blend a b t)-(1-t)*f a-t*f b) (Icc (0:ℝ) 1) :=
    (hf.sub (by fun_prop)).sub (by fun_prop)
  have m : AEMeasurable (integrand f a b) (volume.restrict (Ioc (0:ℝ) 1)) :=
    ((hnum.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).div
      ((show Continuous (fun t : ℝ => t*(1-t)) by fun_prop).measurable.aemeasurable)
  let : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; simp⟩
  refine (integrable_const (ε*(a-b)^2)).mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact point_bound hε h ha hb (Ioc_subset_Icc_self ht)

theorem integrable {f : ℝ → ℝ} {u v a b : ℝ}
    (hf : ∀ t ∈ Icc u v, ContDiffAt ℝ 2 f t)
    (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) :
    IntervalIntegrable (integrand f a b) volume 0 1 := by
  have hc : ContinuousOn f (Icc u v) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (deriv (deriv f)) (Icc u v) := by
    intro t ht
    exact (((hf t ht).derivWithin (m:=1) (by norm_num)).derivWithin (m:=0)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂
  let ε := max C 0
  have hε : 0 ≤ ε := le_max_right _ _
  have hB : ∀ t ∈ Icc u v, |deriv (deriv f) t| ≤ ε := fun t ht => by
    rw [← Real.norm_eq_abs]
    exact (hC t ht).trans (le_max_left _ _)
  exact integrable_of_taylor hε hc
    (fun x hx y hy => WarmApprox.taylor_bound hf hε hB hx hy) ha hb

theorem integrand_add (f g : ℝ → ℝ) (a b : ℝ) :
    integrand (fun t => f t+g t) a b =
      fun t => integrand f a b t+integrand g a b t := by
  funext t
  unfold integrand
  rw [← add_div]
  congr 1
  ring

theorem integrand_neg (f : ℝ → ℝ) (a b : ℝ) :
    integrand (fun t => -f t) a b = fun t => -integrand f a b t := by
  funext t
  unfold integrand
  rw [← neg_div]
  congr 1
  ring

theorem integrand_sub (f g : ℝ → ℝ) (a b : ℝ) :
    integrand (fun t => f t-g t) a b = fun t => integrand f a b t-integrand g a b t := by
  funext t
  unfold integrand
  rw [← sub_div]
  congr 1
  ring

theorem integrand_mul (r : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    integrand (fun t => r*f t) a b = fun t => r*integrand f a b t := by
  funext t
  unfold integrand
  rw [← mul_div_assoc]
  congr 1
  ring

theorem U_add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable (integrand f a b) volume 0 1)
    (hg : IntervalIntegrable (integrand g a b) volume 0 1) :
    U (fun t => f t+g t) a b = U f a b+U g a b := by
  rw [U,integrand_add,intervalIntegral.integral_add hf hg,U,U]

theorem U_sub {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable (integrand f a b) volume 0 1)
    (hg : IntervalIntegrable (integrand g a b) volume 0 1) :
    U (fun t => f t-g t) a b = U f a b-U g a b := by
  rw [U,integrand_sub,intervalIntegral.integral_sub hf hg,U,U]

theorem U_const_mul (r : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    U (fun t => r*f t) a b = r*U f a b := by
  rw [U,integrand_mul,intervalIntegral.integral_const_mul,U]

theorem U_const (r a b : ℝ) : U (fun _ => r) a b = 0 := by
  have e : integrand (fun _ => r) a b = fun _ => 0 := by
    funext t
    unfold integrand
    rw [show r-(1-t)*r-t*r = 0 by ring,zero_div]
  rw [U,e,intervalIntegral.integral_zero]

end Lattice.WarmU
#print axioms Lattice.WarmU.integrable
#print axioms Lattice.WarmU.bound
