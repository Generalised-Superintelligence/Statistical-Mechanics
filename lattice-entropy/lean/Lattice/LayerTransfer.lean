module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Transfer of a zero variance discrepancy to absolutely continuous tests

The derivative bound allows bounded continuous approximations of the
derivative in L¹. Centering the approximations preserves both endpoint
values. Their primitives are continuously differentiable and are dominated
in absolute value by a finite multiple of the variance test.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Lattice.LayerTransfer

abbrev Test := ℝ → ℝ
abbrev Functional := Test →ₗ[ℝ] ℝ

def Primitive (f g : Test) : Prop :=
  IntegrableOn g (Ioc 0 1) ∧
    ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in Ioc 0 x, g t

def AC (f : Test) : Prop := ∃ g, Primitive f g

def ZeroBoundary (f : Test) : Prop := f 0 = 0 ∧ f 1 = 0

def Nonnegative (f : Test) : Prop := ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x

def AffineZero (L : Functional) : Prop :=
  ∀ a b : ℝ, L (fun x => a*x+b) = 0

def DerivativeBound (L : Functional) (C : ℝ) : Prop :=
  ∀ f g : Test, ZeroBoundary f → Primitive f g →
    |L f| ≤ C * ∫ t in Ioc (0:ℝ) 1, |g t|

def SmoothPositive (L : Functional) : Prop :=
  ∀ f : Test, ContDiff ℝ 1 f → ZeroBoundary f → Nonnegative f → 0 ≤ L f

def Positive (L : Functional) : Prop :=
  ∀ f : Test, AC f → ZeroBoundary f → Nonnegative f → 0 ≤ L f

def variance : Test := fun x => x*(1-x)

theorem variance_zero : ZeroBoundary variance := by norm_num [ZeroBoundary,variance]

theorem variance_nonnegative : Nonnegative variance := by
  intro x hx
  exact mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

theorem variance_smooth : ContDiff ℝ 1 variance := by
  unfold variance
  fun_prop

theorem subset_interval {x : ℝ} (h : x ≤ 1) : Ioc (0:ℝ) x ⊆ Ioc 0 1 :=
  fun _ ht => ⟨ht.1,ht.2.trans h⟩

theorem Primitive.sub {f g F G : Test} (a : Primitive f g) (b : Primitive F G) :
    Primitive (f-F) (g-G) := by
  refine ⟨a.1.sub b.1,?_⟩
  intro x hx
  simp only [Pi.sub_apply]
  rw [integral_sub (a.1.mono_set (subset_interval hx.2))
    (b.1.mono_set (subset_interval hx.2)),a.2 x hx,b.2 x hx]
  ring

theorem Primitive.smul {f g : Test} (a : Primitive f g) (c : ℝ) :
    Primitive (c • f) (c • g) := by
  refine ⟨a.1.const_mul c,?_⟩
  intro x hx
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,a.2 x hx]
  ring

theorem Primitive.add {f g F G : Test} (a : Primitive f g) (b : Primitive F G) :
    Primitive (f+F) (g+G) := by
  refine ⟨a.1.add b.1,?_⟩
  intro x hx
  simp only [Pi.add_apply]
  rw [integral_add (a.1.mono_set (subset_interval hx.2))
    (b.1.mono_set (subset_interval hx.2)),a.2 x hx,b.2 x hx]
  ring

theorem primitive_boundary {f g : Test} (a : Primitive f g) (b : ZeroBoundary f) :
    (∫ t in Ioc (0:ℝ) 1, g t) = 0 := by
  have h := a.2 1 (by norm_num)
  change f 0 = 0 ∧ f 1 = 0 at b
  rw [b.1,b.2,zero_add] at h
  exact h.symm

def integralPrimitive (g : Test) : Test := fun x => ∫ t in 0..x, g t

theorem primitive_continuous {g : Test} (a : Continuous g) :
    Primitive (integralPrimitive g) g := by
  refine ⟨(a.intervalIntegrable 0 1).1,?_⟩
  intro x hx
  simp only [integralPrimitive,intervalIntegral.integral_same,zero_add,intervalIntegral.integral_of_le hx.1]

theorem primitive_hasDerivAt {g : Test} (a : Continuous g) (x : ℝ) :
    HasDerivAt (integralPrimitive g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable 0 x)
    a.stronglyMeasurable.stronglyMeasurableAtFilter a.continuousAt

theorem smooth_of_deriv {f g : Test} (a : Continuous g)
    (d : ∀ x, HasDerivAt f (g x) x) : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (d x).differentiableAt, by rw [funext (fun x => (d x).deriv)]; exact a⟩

theorem primitive_smooth {g : Test} (a : Continuous g) :
    ContDiff ℝ 1 (integralPrimitive g) := smooth_of_deriv a (primitive_hasDerivAt a)

theorem primitive_of_deriv {f g : Test} (a : Continuous g)
    (d : ∀ x, HasDerivAt f (g x) x) : Primitive f g := by
  refine ⟨(a.intervalIntegrable 0 1).1,?_⟩
  intro x hx
  rw [← intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y) (a.intervalIntegrable 0 x)]
  ring

theorem variance_primitive : Primitive variance (fun x => 1-2*x) := by
  have d : ∀ x : ℝ, HasDerivAt variance (1-2*x) x := by
    intro x
    unfold variance
    convert (hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x)) using 1
    · rfl
    · simp [id]
      ring
  have c : Continuous (fun x : ℝ => 1-2*x) := by fun_prop
  exact primitive_of_deriv c d

theorem norm_integral_interval {g : Test} {a b M : ℝ} (h : a ≤ b)
    (bound : ∀ x, |g x| ≤ M) :
    |∫ t in Ioc a b, g t| ≤ M*(b-a) := by
  let _ : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have h' := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc a b))
    (f := g) (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using bound t)
  simpa only [Real.norm_eq_abs,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)] using h'

theorem primitive_bound {f g : Test} {M : ℝ} (m : 0 ≤ M) (a : Primitive f g)
    (b : ZeroBoundary f) (bound : ∀ t, |g t| ≤ M) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |f x| ≤ 2*M*variance x := by
  have z := primitive_boundary a b
  have u : f x = ∫ t in Ioc 0 x, g t := by simpa only [b.1,zero_add] using a.2 x hx
  have p : IntervalIntegrable g volume 0 x :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1 |>.mpr (a.1.mono_set (subset_interval hx.2))
  have q : IntervalIntegrable g volume x 1 :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2 |>.mpr
      (a.1.mono_set fun t ht => ⟨hx.1.trans_lt ht.1,ht.2⟩)
  have e := intervalIntegral.integral_add_adjacent_intervals p q
  rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.2,
    intervalIntegral.integral_of_le zero_le_one,← u,z] at e
  have first : |f x| ≤ M*x := by simpa only [u,sub_zero] using norm_integral_interval hx.1 bound
  have last : |f x| ≤ M*(1-x) := by
    rw [show f x = -(∫ t in Ioc x 1, g t) by linarith,abs_neg]
    exact norm_integral_interval hx.2 bound
  simp only [variance]
  by_cases h : x ≤ 1/2
  · exact first.trans (by nlinarith [mul_nonneg (mul_nonneg m hx.1) (show 0 ≤ 1-2*x by linarith)])
  · have h₁ : 0 ≤ 2*x-1 := by linarith
    have h₂ := mul_nonneg (mul_nonneg m (sub_nonneg.mpr hx.2)) h₁
    exact last.trans (by nlinarith [h₂])

theorem smooth_zero (L : Functional) (pos : SmoothPositive L) (v : L variance = 0)
    {f g : Test} {M : ℝ} (m : 0 ≤ M) (hf : ContDiff ℝ 1 f)
    (h : Primitive f g) (z : ZeroBoundary f) (bound : ∀ t, |g t| ≤ M) : L f = 0 := by
  let F := (2*M) • variance
  have cs : ContDiff ℝ 1 F := ContDiff.const_smul (2*M) variance_smooth
  have plus : Nonnegative (F+f) := by
    intro x hx
    have e := (abs_le.mp (primitive_bound m h z bound x hx)).1
    simpa only [F,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using (show 0 ≤ 2*M*variance x+f x by linarith)
  have minus : Nonnegative (F-f) := by
    intro x hx
    have e := (abs_le.mp (primitive_bound m h z bound x hx)).2
    simpa only [F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using (show 0 ≤ 2*M*variance x-f x by linarith)
  have zp : ZeroBoundary (F+f) := by simp [ZeroBoundary,F,variance,z.1,z.2]
  have zm : ZeroBoundary (F-f) := by simp [ZeroBoundary,F,variance,z.1,z.2]
  have p := pos _ (cs.add hf) zp plus
  have q := pos _ (cs.sub hf) zm minus
  have hz : L F = 0 := by
    change L ((2*M) • variance) = 0
    rw [map_smul,v,smul_zero]
  change 0 ≤ L (F+f) at p
  change 0 ≤ L (F-f) at q
  rw [map_add,hz,zero_add] at p
  rw [map_sub,hz,zero_sub] at q
  linarith

theorem approximate {f g : Test} (h : Primitive f g) (z : ZeroBoundary f)
    {ε : ℝ} (e : 0 < ε) :
    ∃ F G : Test, ∃ M : ℝ, 0 ≤ M ∧ ContDiff ℝ 1 F ∧
      Continuous G ∧ (∀ x, HasDerivAt F (G x) x) ∧
      Primitive F G ∧ ZeroBoundary F ∧ (∀ t, |G t| ≤ M) ∧
        (∫ t in Ioc (0:ℝ) 1, |g t-G t|) ≤ 2*ε := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
  have gInt : Integrable g μ := h.1
  obtain ⟨c,δ,cInt⟩ := gInt.exists_boundedContinuous_integral_sub_le e
  simp only [Real.norm_eq_abs] at δ
  let m := ∫ t, c t ∂μ
  let G : Test := fun t => c t-m
  have constInt : Integrable (fun _ : ℝ => m) μ := integrable_const _
  have mass (k : ℝ) : (∫ _t, k ∂μ) = k := by
    simp [μ,Measure.real,Real.volume_Ioc,smul_eq_mul]
  have GInt : Integrable G μ := cInt.sub constInt
  have gc := norm_integral_le_integral_norm (μ := μ) (fun t => g t-c t)
  rw [integral_sub gInt cInt,primitive_boundary h z,zero_sub,norm_neg,Real.norm_eq_abs] at gc
  simp only [Real.norm_eq_abs] at gc
  have mm : |m| ≤ ε := gc.trans δ
  have zero : (∫ t, G t ∂μ) = 0 := by
    rw [show (∫ t, G t ∂μ) = ∫ t, c t-m ∂μ by rfl,integral_sub cInt constInt,mass]
    exact sub_self m
  have con : Continuous G := c.continuous.sub continuous_const
  refine ⟨integralPrimitive G,G,‖c‖+|m|,by positivity,primitive_smooth con,
    con,primitive_hasDerivAt con,primitive_continuous con,⟨intervalIntegral.integral_same,?_⟩,fun t => ?_,?_⟩
  · rw [integralPrimitive,intervalIntegral.integral_of_le zero_le_one]
    exact zero
  · exact (abs_sub _ _).trans (add_le_add_left (by
      simpa only [Real.norm_eq_abs] using c.norm_coe_le_norm t) _)
  · have k : (∫ t, |g t-G t| ∂μ) ≤ ∫ t, |g t-c t|+|m| ∂μ :=
      integral_mono (gInt.sub GInt).abs ((gInt.sub cInt).abs.add (integrable_const _))
        (fun t => by dsimp [G]; rw [show g t-(c t-m) = g t-c t+m by ring]; exact abs_add_le _ _)
    have iy : Integrable (fun t => |g t-c t|) μ := (gInt.sub cInt).abs
    rw [integral_add iy (integrable_const _),mass] at k
    linarith

/-- A bounded derivative functional vanishes on every zero-boundary absolutely
continuous test once its variance value vanishes. Smooth positivity suffices. -/
theorem zero_of_variance (L : Functional) {C : ℝ} (c : 0 ≤ C)
    (bound : DerivativeBound L C) (pos : SmoothPositive L) (v : L variance = 0)
    {f : Test} (h : AC f) (z : ZeroBoundary f) : L f = 0 := by
  obtain ⟨g,hg⟩ := h
  have e : |L f| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε p
    let δ := ε/(2*(C+1))
    have d : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨F,G,M,m,sm,_,_,pF,zF,bF,err⟩ := approximate hg z d
    have zz : ZeroBoundary (f-F) := by simp [ZeroBoundary,z.1,z.2,zF.1,zF.2]
    have est := bound _ _ zz (hg.sub pF)
    rw [map_sub,smooth_zero L pos v m sm pF zF bF,sub_zero] at est
    have ef : (∫ t in Ioc (0:ℝ) 1, |(g-G) t|) ≤ 2*δ := err
    have j := est.trans (mul_le_mul_of_nonneg_left ef c)
    have k : C*(2*δ) ≤ ε := by
      have q : C/(C+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc
        C*(2*δ) = ε*(C/(C+1)) := by
          dsimp [δ]
          field_simp [show C+1 ≠ 0 by positivity]
        _ ≤ ε := mul_le_of_le_one_right p.le q
    simpa only [zero_add] using j.trans k
  exact abs_eq_zero.mp (le_antisymm e (abs_nonneg _))

theorem uniform_error {f g : Test} (a : Primitive f g) (z : ZeroBoundary f)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |f x| ≤ ∫ t in Ioc (0:ℝ) 1, |g t| := by
  have e := norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 x)) g
  have u : f x = ∫ t in Ioc 0 x, g t := by simpa only [z.1,zero_add] using a.2 x hx
  rw [← u,Real.norm_eq_abs] at e
  simp only [Real.norm_eq_abs] at e
  exact e.trans (setIntegral_mono_set a.1.abs (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ ht => subset_interval hx.2 ht))

/-- Positivity on absolutely continuous tests gives the reverse implication
whenever the test dominates a positive multiple of variance. -/
theorem variance_of_zero (L : Functional) (pos : Positive L)
    {f : Test} (h : AC f) (z : ZeroBoundary f) {c : ℝ} (p : 0 < c)
    (lower : ∀ x ∈ Icc (0:ℝ) 1, c*variance x ≤ f x) (v : L f = 0) :
    L variance = 0 := by
  obtain ⟨g,hg⟩ := h
  have vp := pos variance ⟨_,variance_primitive⟩ variance_zero variance_nonnegative
  have zz : ZeroBoundary (f-c • variance) := by simp [ZeroBoundary,z.1,z.2,variance]
  have nn : Nonnegative (f-c • variance) := fun x hx => sub_nonneg.mpr (lower x hx)
  have e := pos (f-c • variance) ⟨_,hg.sub (variance_primitive.smul c)⟩ zz nn
  change 0 ≤ L (f-c • variance) at e
  rw [map_sub,map_smul,v,zero_sub,neg_nonneg,smul_eq_mul] at e
  exact le_antisymm (nonpos_of_mul_nonpos_right e p) vp

#print axioms zero_of_variance
#print axioms variance_of_zero

end Lattice.LayerTransfer
