module

public import Lattice.LayerTransferPoisson
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Density of the nonnegative compactly supported quotient tests

Regularize the quotient of a positive zero-boundary test by variance
with a positive denominator. The endpoint factors are kept exact.
A fixed bump makes the quotient compactly supported. The derivative
error tends to zero in L¹, including at the two endpoints, where the
original function is dominated by a multiple of variance.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace Lattice.LayerTransfer

def ratioSlope (δ x : ℝ) : ℝ := δ^2 / (Real.sqrt (x^2+δ^2))^3

theorem ratioSlope_nonnegative (δ x : ℝ) : 0 ≤ ratioSlope δ x := by
  unfold ratioSlope
  positivity

theorem ratio_deriv {δ : ℝ} (p : 0 < δ) (x : ℝ) :
    HasDerivAt (ratio δ) (ratioSlope δ x) x := by
  have h := ((hasDerivAt_id' x).pow 2).add_const (δ^2)
  have a := h.sqrt (show x^2+δ^2 ≠ 0 by positivity)
  have b := (hasDerivAt_id' x).div a (sqrt_pos p x).ne'
  convert b using 1
  · rfl
  · change δ^2/(Real.sqrt (x^2+δ^2))^3 =
      (1*Real.sqrt (x^2+δ^2)-x*((2*x^1*1)/(2*Real.sqrt (x^2+δ^2))))/
        (Real.sqrt (x^2+δ^2))^2
    field_simp [(sqrt_pos p x).ne']
    nlinarith [Real.sq_sqrt (show 0 ≤ x^2+δ^2 by positivity)]

theorem regularize_le_abs {δ : ℝ} (p : 0 ≤ δ) (x : ℝ) : regularize δ x ≤ |x| := by
  rw [regularize,sub_le_iff_le_add,Real.sqrt_le_left (by positivity)]
  have h := mul_nonneg (abs_nonneg x) p
  nlinarith [sq_abs x]

theorem ratioSlope_mul_le_one {δ x : ℝ} (p : 0 < δ) (h : 0 ≤ x) :
    ratioSlope δ x * x ≤ 1 := by
  have k := (Real.abs_le_sqrt (show x^2 ≤ x^2+δ^2 by nlinarith [sq_nonneg δ]))
  rw [abs_of_nonneg h] at k
  rw [ratioSlope,div_mul_eq_mul_div,div_le_one (by positivity)]
  calc
    δ^2*x ≤ (Real.sqrt (x^2+δ^2))^2*x := by
      rw [Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg x]) h
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left k (sq_nonneg _)

theorem ratioSlope_limit {x : ℝ} (p : 0 < x) :
    Tendsto (fun n => ratioSlope (stepSize n) x) atTop (𝓝 0) := by
  have s := ((tendsto_const_nhds (x := x^2)).add (step_limit.pow 2)).sqrt
  simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq p.le] at s
  have h := (step_limit.pow 2).div (s.pow 3) (pow_ne_zero _ p.ne')
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_div] at h
  convert h using 1
  funext n
  rfl

theorem regularize_limit (x : ℝ) :
    Tendsto (fun n => regularize (stepSize n) x) atTop (𝓝 |x|) := by
  have s := ((tendsto_const_nhds (x := x^2)).add (step_limit.pow 2)).sqrt.sub step_limit
  simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,sub_zero,
    Real.sqrt_sq_eq_abs,regularize] using s

theorem regularize_smooth {δ : ℝ} (p : 0 < δ) : ContDiff ℝ 1 (regularize δ) :=
  smooth_of_deriv (ratio_continuous p) (regularize_deriv p)

theorem variance_derivative (x : ℝ) : HasDerivAt variance (1-2*x) x := by
  unfold variance
  convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1) using 1
  ring

theorem interval_bound {g : Test} {M : ℝ} {a b : ℝ} (ab : a ≤ b)
    (p : ∀ x ∈ Ioc a b, |g x| ≤ M) : |∫ t in Ioc a b, g t| ≤ M*(b-a) := by
  let _ : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc a b))
    (f := g) (C := M) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      simpa only [Real.norm_eq_abs] using p x hx)
  simpa only [Real.norm_eq_abs,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ab)] using h

theorem smooth_variance_bound {f : Test} (h : ContDiff ℝ 1 f) (z : ZeroBoundary f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0:ℝ) 1, |deriv f x| ≤ M ∧ |f x| ≤ 2*M*variance x := by
  have c := (h.continuous_deriv (by norm_num)).abs
  have compact := isCompact_Icc.image c (s := Icc (0:ℝ) 1)
  obtain ⟨K,hK⟩ := compact.bddAbove
  let M := max K 0
  have m : 0 ≤ M := le_max_right _ _
  have b : ∀ x ∈ Icc (0:ℝ) 1, |deriv f x| ≤ M :=
    fun x hx => (hK ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  refine ⟨M,m,fun x hx => ⟨b x hx,?_⟩⟩
  have a := smooth_primitive h
  have zero := primitive_boundary a z
  have u : f x = ∫ t in Ioc 0 x, deriv f t := by
    simpa only [z.1,zero_add] using a.2 x hx
  have d := h.continuous_deriv (by norm_num)
  have adj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (d.intervalIntegrable 0 x) (d.intervalIntegrable x 1)
  rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.2,
    intervalIntegral.integral_of_le zero_le_one,← u,zero] at adj
  have first : |f x| ≤ M*x := by
    rw [u]
    simpa only [sub_zero] using
      interval_bound hx.1 (fun t ht => b t ⟨ht.1.le,ht.2.trans hx.2⟩)
  have last : |f x| ≤ M*(1-x) := by
    rw [show f x = -(∫ t in Ioc x 1, deriv f t) by linarith,abs_neg]
    exact interval_bound hx.2 (fun t ht => b t ⟨hx.1.trans ht.1.le,ht.2⟩)
  unfold variance
  by_cases k : x ≤ 1/2
  · exact first.trans (by nlinarith [mul_nonneg (mul_nonneg m hx.1) (show 0 ≤ 1-2*x by linarith)])
  · have q : 0 ≤ 2*x-1 := by linarith
    have r := mul_nonneg (mul_nonneg m (sub_nonneg.mpr hx.2)) q
    exact last.trans (by nlinarith [r])

theorem strict_smooth_positive_of_atoms (L : Functional) {C : ℝ} (c : 0 ≤ C)
    (db : DerivativeBound L C) (pos : AtomPositive L)
    {f : Test} (hf : ContDiff ℝ 1 f) (z : ZeroBoundary f)
    (positive : ∀ x ∈ Ioo (0:ℝ) 1, 0 < f x) : 0 ≤ L f := by
  let B : ContDiffBump (1/2:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let q := fun n x => B x * (regularize (stepSize n) (f x) /
    Real.sqrt ((variance x)^2+(stepSize n)^2))
  let F := fun n x => variance x*q n x
  let raw := fun n x => ratio (stepSize n) (variance x)*regularize (stepSize n) (f x)
  let D := fun n x => ratioSlope (stepSize n) (variance x)*(1-2*x)*
      regularize (stepSize n) (f x) +
    ratio (stepSize n) (variance x)*ratio (stepSize n) (f x)*deriv f x
  have qs n : ContDiff ℝ 1 (q n) := by
    have a := (regularize_smooth (step_pos n)).comp hf
    have sp := step_pos n
    have b := ((variance_smooth.pow 2).add (contDiff_const (c := (stepSize n)^2))).sqrt
      (fun x => (show variance x^2+stepSize n^2 ≠ 0 by positivity))
    exact B.contDiff.mul (a.div b (fun x => (sqrt_pos (step_pos n) (variance x)).ne'))
  have qc n : HasCompactSupport (q n) := B.hasCompactSupport.mul_right
  have qn n x : 0 ≤ q n x := mul_nonneg B.nonneg
    (div_nonneg (regularize_nonneg (step_pos n).le (f x)) (Real.sqrt_nonneg _))
  have fs n : ContDiff ℝ 1 (F n) := variance_smooth.mul (qs n)
  have fz n : ZeroBoundary (F n) := by simp [F,variance,ZeroBoundary]
  have fpos n : 0 ≤ L (F n) := poisson_positive_compact L c db pos (qs n) (qc n) (qn n)
  have fd n x (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt (F n) (D n x) x := by
    have a := (ratio_deriv (step_pos n) (variance x)).comp x (variance_derivative x)
    have b := (regularize_deriv (step_pos n) (f x)).comp x
      ((hf.differentiable (by norm_num) x).hasDerivAt)
    have dr : HasDerivAt (raw n) (D n x) x := by
      convert a.mul b using 1
      · rfl
      · dsimp [D,Function.comp_def]
        ring
    apply dr.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ) < 1/4 by norm_num)] with t ht
    have xd : dist x (1/2:ℝ) ≤ 1/2 := by
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    have bt : B t = 1 := B.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall]
      have h := dist_triangle t x (1/2:ℝ)
      change dist t x < 1/4 at ht
      change dist t (1/2:ℝ) ≤ 1
      linarith)
    dsimp [F,q,raw,ratio]
    rw [bt,one_mul]
    ring
  obtain ⟨M,m,MB⟩ := smooth_variance_bound hf z
  have Dbound n x (hx : x ∈ Icc (0:ℝ) 1) : |D n x| ≤ 3*M := by
    have v := variance_nonnegative x hx
    have vd : |1-2*x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
    let a := ratioSlope (stepSize n) (variance x)
    let r := regularize (stepSize n) (f x)
    have ap : 0 ≤ a := ratioSlope_nonnegative _ _
    have rp : 0 ≤ r := regularize_nonneg (step_pos n).le _
    have ar : a*r ≤ 2*M := by
      calc
        _ ≤ a*(2*M*variance x) := mul_le_mul_of_nonneg_left
          ((regularize_le_abs (step_pos n).le _).trans (MB x hx).2) ap
        _ = 2*M*(a*variance x) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (ratioSlope_mul_le_one (step_pos n) v)
    dsimp only [D]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ap,abs_of_nonneg rp,abs_mul,abs_mul]
    have first : a * |1-2*x| * r ≤ 2*M := by
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ap vd) rp).trans ar
    have second : |ratio (stepSize n) (variance x)| * |ratio (stepSize n) (f x)| * |deriv f x| ≤ M :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (ratio_bound (step_pos n) _) (ratio_bound (step_pos n) _)
          (abs_nonneg _) zero_le_one) (abs_nonneg _)).trans (by simpa using (MB x hx).1)
    linarith
  have Dlimit (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun n => D n x) atTop (𝓝 (deriv f x)) := by
    have v : 0 < variance x := mul_pos hx.1 (sub_pos.mpr hx.2)
    have a := ((ratioSlope_limit v).mul_const (1-2*x)).mul (regularize_limit (f x))
    have b := ((ratio_limit v tendsto_const_nhds).mul
      (ratio_limit (positive x hx) tendsto_const_nhds)).mul_const (deriv f x)
    simpa only [D,zero_mul,one_mul,zero_add] using a.add b
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
  let E := fun n x => |deriv f x-deriv (F n) x|
  have Ein (n : ℕ) : Integrable (E n) μ :=
    ((smooth_primitive hf).1.sub (smooth_primitive (fs n)).1).abs
  have Em (n : ℕ) : AEStronglyMeasurable (E n) μ := (Ein n).aestronglyMeasurable
  have Eb n : ∀ᵐ x ∂μ, ‖E n x‖ ≤ 4*M := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
    change ‖abs (deriv f x-deriv (F n) x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_abs,(fd n x hx').deriv]
    exact (abs_sub _ _).trans (by linarith [(MB x hx').1,Dbound n x hx'])
  have interior_ae : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by simp [ae_iff]
    filter_upwards [hn] with x hx hx'
    exact ⟨hx'.1,lt_of_le_of_ne hx'.2 hx⟩
  have Elimit : Tendsto (fun n => ∫ x, E n x ∂μ) atTop (𝓝 0) := by
    have t := tendsto_integral_of_dominated_convergence (μ := μ) (F := E) (f := fun _ => (0:ℝ))
      (fun _ => 4*M) Em (integrable_const _) Eb (by
        filter_upwards [interior_ae] with x hx
        have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
        have l := ((tendsto_const_nhds (x := deriv f x)).sub (Dlimit x hx)).abs
        have eq (n : ℕ) : deriv (F n) x = D n x := (fd n x hx').deriv
        simpa only [E,eq,sub_self,abs_zero] using l)
    simpa only [integral_zero] using t
  have upper n : |L (F n)-L f| ≤ C*(∫ t, E n t ∂μ) := by
    have zz : ZeroBoundary (f-F n) := by simp [ZeroBoundary,z.1,z.2,(fz n).1,(fz n).2]
    have k := db _ _ zz ((smooth_primitive hf).sub (smooth_primitive (fs n)))
    rwa [map_sub,abs_sub_comm] at k
  have lim : Tendsto (fun n => L (F n)) atTop (𝓝 (L f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs] using upper n) ?_
    simpa only [mul_zero] using Elimit.const_mul C
  exact ge_of_tendsto' lim fpos

theorem smooth_positive_of_atoms (L : Functional) {C : ℝ} (c : 0 ≤ C)
    (db : DerivativeBound L C) (pos : AtomPositive L) : SmoothPositive L := by
  intro f hf z nn
  have h n : 0 ≤ L f + stepSize n*L variance := by
    let F := f+stepSize n • variance
    have cs : ContDiff ℝ 1 F := hf.add (ContDiff.const_smul (stepSize n) variance_smooth)
    have zz : ZeroBoundary F := by simp [ZeroBoundary,F,variance,z.1,z.2]
    have strict : ∀ x ∈ Ioo (0:ℝ) 1, 0 < F x := by
      intro x hx
      have p := mul_pos (step_pos n) (mul_pos hx.1 (sub_pos.mpr hx.2))
      have q := nn x ⟨hx.1.le,hx.2.le⟩
      change 0 < f x + stepSize n*(x*(1-x))
      linarith
    have e := strict_smooth_positive_of_atoms L c db pos cs zz strict
    change 0 ≤ L (f+stepSize n • variance) at e
    simpa only [map_add,map_smul,smul_eq_mul] using e
  have l : Tendsto (fun n => L f + stepSize n*L variance) atTop (𝓝 (L f)) := by
    simpa only [zero_mul,add_zero] using tendsto_const_nhds.add (step_limit.mul_const (L variance))
  exact ge_of_tendsto' l h

theorem positive_of_atoms (L : Functional) {C : ℝ} (c : 0 ≤ C)
    (db : DerivativeBound L C) (pos : AtomPositive L) : Positive L :=
  positive_of_smooth L c db (smooth_positive_of_atoms L c db pos)

theorem variance_iff_of_atoms (L : Functional) {C : ℝ} (c : 0 ≤ C)
    (db : DerivativeBound L C) (pos : AtomPositive L)
    {f : Test} (h : AC f) (z : ZeroBoundary f) {b : ℝ} (p : 0 < b)
    (lower : ∀ x ∈ Icc (0:ℝ) 1, b*variance x ≤ f x) :
    L variance = 0 ↔ L f = 0 :=
  variance_iff L c db (smooth_positive_of_atoms L c db pos) h z p lower

theorem additive_estimate_of_atoms {f : Test} (h : AC f) (z : ZeroBoundary f)
    {ε : ℝ} (e : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : Functional) (C : ℝ), 0 ≤ C →
      DerivativeBound L C → AtomPositive L → |L f| ≤ M*L variance+ε*C := by
  obtain ⟨M,m,H⟩ := additive_estimate h z e
  exact ⟨M,m,fun L C c db pos => H L C c db (positive_of_atoms L c db pos)⟩

#print axioms smooth_positive_of_atoms
#print axioms positive_of_atoms
#print axioms variance_iff_of_atoms
#print axioms additive_estimate_of_atoms

end Lattice.LayerTransfer
