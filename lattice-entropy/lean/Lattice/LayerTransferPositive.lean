module

public import Lattice.LayerTransfer
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Extending positivity to absolutely continuous tests

A square-root smoothing of the absolute value preserves nonnegativity
and the two zero endpoint values of a smooth approximation. For a test
positive in the open interval, the derivative multiplier tends to one
almost everywhere and is bounded by one. A positive variance perturbation
then removes the strict positivity requirement.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Lattice.LayerTransfer

def stepSize (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem step_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

theorem step_limit : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def regularize (δ x : ℝ) : ℝ := Real.sqrt (x^2+δ^2)-δ

def ratio (δ x : ℝ) : ℝ := x/Real.sqrt (x^2+δ^2)

theorem regularize_nonneg {δ : ℝ} (h : 0 ≤ δ) (x : ℝ) : 0 ≤ regularize δ x := by
  rw [regularize,sub_nonneg]
  calc
    δ = Real.sqrt (δ^2) := (Real.sqrt_sq h).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

theorem regularize_zero {δ : ℝ} (h : 0 ≤ δ) : regularize δ 0 = 0 := by
  simp [regularize,Real.sqrt_sq h]

theorem sqrt_pos {δ : ℝ} (p : 0 < δ) (x : ℝ) :
    0 < Real.sqrt (x^2+δ^2) := by positivity

theorem ratio_bound {δ : ℝ} (p : 0 < δ) (x : ℝ) : |ratio δ x| ≤ 1 := by
  rw [ratio,abs_div,abs_of_pos (sqrt_pos p x),div_le_one (sqrt_pos p x)]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg δ])

theorem ratio_continuous {δ : ℝ} (p : 0 < δ) : Continuous (ratio δ) :=
  continuous_id.div ((continuous_id.pow 2).add continuous_const).sqrt
    (fun x => (sqrt_pos p x).ne')

theorem regularize_deriv {δ : ℝ} (p : 0 < δ) (x : ℝ) :
    HasDerivAt (regularize δ) (ratio δ x) x := by
  have a := ((hasDerivAt_id x).pow 2).add (hasDerivAt_const x (δ^2))
  have b := (a.sqrt (show x^2+δ^2 ≠ 0 by positivity)).sub (hasDerivAt_const x δ)
  convert b using 1
  · rfl
  · norm_num [ratio,id,Pi.add_apply,Pi.pow_apply]
    field_simp [(sqrt_pos p x).ne']

theorem ratio_limit {x : ℝ} (p : 0 < x) {F : ℕ → ℝ}
    (h : Tendsto F atTop (𝓝 x)) : Tendsto (fun n => ratio (stepSize n) (F n)) atTop (𝓝 1) := by
  have a := ((h.pow 2).add (step_limit.pow 2)).sqrt
  simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq p.le] at a
  have b := h.div a p.ne'
  rw [div_self p.ne'] at b
  convert b using 1
  funext n
  rfl

theorem strict_positive_of_smooth (L : Functional) {C : ℝ} (c : 0 ≤ C)
    (bound : DerivativeBound L C) (pos : SmoothPositive L) {f g : Test}
    (h : Primitive f g) (z : ZeroBoundary f)
    (positive : ∀ x ∈ Ioo (0:ℝ) 1, 0 < f x) : 0 ≤ L f := by
  choose F G M hM fs gc fd fp fz gb error using
    (fun n : ℕ => approximate h z (step_pos n))
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let S := fun n x => ratio (stepSize n) (F n x)
  let H := fun n x => regularize (stepSize n) (F n x)
  let D := fun n x => S n x * G n x
  have Scont n : Continuous (S n) := (ratio_continuous (step_pos n)).comp (fs n).continuous
  have Dcont n : Continuous (D n) := (Scont n).mul (gc n)
  have Hd n x : HasDerivAt (H n) (D n x) x :=
    (regularize_deriv (step_pos n) _).comp x (fd n x)
  have Hp n : Primitive (H n) (D n) := primitive_of_deriv (Dcont n) (Hd n)
  have Hz n : ZeroBoundary (H n) := by
    have b := fz n
    exact ⟨by dsimp [H]; rw [b.1,regularize_zero (step_pos n).le],
      by dsimp [H]; rw [b.2,regularize_zero (step_pos n).le]⟩
  have Hpos n : 0 ≤ L (H n) :=
    pos _ (smooth_of_deriv (Dcont n) (Hd n)) (Hz n)
      (fun x _ => regularize_nonneg (step_pos n).le (F n x))
  have Sbound n x : |S n x| ≤ 1 := ratio_bound (step_pos n) _
  have Flimit (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have lim : Tendsto (fun n => 2*stepSize n) atTop (𝓝 0) := by
      simpa only [mul_zero] using step_limit.const_mul 2
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) lim
    have zz : ZeroBoundary (f-F n) := by simp [ZeroBoundary,z.1,z.2,(fz n).1,(fz n).2]
    have e := (uniform_error (h.sub (fp n)) zz x hx).trans (error n)
    simpa only [Real.norm_eq_abs,abs_sub_comm,Pi.sub_apply] using e
  have Slimit (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun n => S n x) atTop (𝓝 1) :=
    ratio_limit (positive x hx) (Flimit x ⟨hx.1.le,hx.2.le⟩)
  have gInt : Integrable g μ := h.1
  let E := fun n x => |(1-S n x)*g x|
  have Ebound (n : ℕ) (x : ℝ) : |E n x| ≤ 2*|g x| := by
    change abs (abs ((1-S n x)*g x)) ≤ _
    rw [abs_abs,abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have b := Sbound n x
    have e := abs_sub (1:ℝ) (S n x)
    rw [abs_one] at e
    linarith
  have Em (n : ℕ) : AEStronglyMeasurable (E n) μ := by
    simpa only [Real.norm_eq_abs,E,Pi.mul_apply,Pi.sub_apply] using
      ((continuous_const.sub (Scont n)).aestronglyMeasurable.mul gInt.aestronglyMeasurable).norm
  have Ei (n : ℕ) : Integrable (E n) μ :=
    (gInt.abs.const_mul 2).mono' (Em n) (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using Ebound n x)
  have Emem : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by simp [ae_iff]
    filter_upwards [hn] with x hx hx'
    exact ⟨hx'.1,lt_of_le_of_ne hx'.2 hx⟩
  have Elimit : Tendsto (fun n => ∫ x, E n x ∂μ) atTop (𝓝 0) := by
    have t := tendsto_integral_of_dominated_convergence (μ := μ) (F := E) (f := fun _ => (0:ℝ))
      (fun x => 2*|g x|) Em (gInt.abs.const_mul 2)
      (fun n => ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using Ebound n x)
      (by filter_upwards [Emem] with x hx
          have l := ((tendsto_const_nhds (x := (1:ℝ))).sub (Slimit x hx)).mul_const (g x)
          simpa only [E,sub_self,zero_mul,abs_zero] using l.abs)
    simpa only [integral_zero] using t
  have pointBound n x : |g x-D n x| ≤ E n x+|g x-G n x| := by
    dsimp only [D,E]
    rw [show g x-S n x*G n x = (1-S n x)*g x+S n x*(g x-G n x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (S n x)]
    have e := mul_le_of_le_one_left (abs_nonneg (g x-G n x)) (Sbound n x)
    linarith
  have derivativeError n :
      (∫ t in Ioc (0:ℝ) 1, |g t-D n t|) ≤ (∫ t, E n t ∂μ)+2*stepSize n := by
    have i : Integrable (fun t => |g t-G n t|) μ := (gInt.sub (fp n).1).abs
    have j : Integrable (fun t => |g t-D n t|) μ := (gInt.sub (Hp n).1).abs
    have e : (∫ t, |g t-D n t| ∂μ) ≤ ∫ t, E n t+|g t-G n t| ∂μ :=
      integral_mono j ((Ei n).add i) (pointBound n)
    rw [integral_add (Ei n) i] at e
    exact e.trans (add_le_add_right (error n) _)
  have upper n : |L (H n)-L f| ≤ C*((∫ t, E n t ∂μ)+2*stepSize n) := by
    have zz : ZeroBoundary (f-H n) := by simp [ZeroBoundary,z.1,z.2,(Hz n).1,(Hz n).2]
    have i := bound _ _ zz (h.sub (Hp n))
    rw [map_sub,abs_sub_comm] at i
    exact i.trans (mul_le_mul_of_nonneg_left (derivativeError n) c)
  have ulim : Tendsto (fun n => C*((∫ t, E n t ∂μ)+2*stepSize n)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      (Elimit.add (step_limit.const_mul 2)).const_mul C
  have Llim : Tendsto (fun n => L (H n)) atTop (𝓝 (L f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs] using upper n) ulim
  exact ge_of_tendsto' Llim Hpos

/-- Positivity on smooth tests extends to every nonnegative AC test
vanishing at both endpoints, with the derivative bound as the only
continuity assumption on the functional. -/
theorem positive_of_smooth (L : Functional) {C : ℝ} (c : 0 ≤ C)
    (bound : DerivativeBound L C) (pos : SmoothPositive L) : Positive L := by
  intro f hf z nn
  obtain ⟨g,hg⟩ := hf
  have h n : 0 ≤ L f + stepSize n*L variance := by
    let F := f+stepSize n • variance
    have P := hg.add (variance_primitive.smul (stepSize n))
    have Z : ZeroBoundary F := by simp [ZeroBoundary,F,variance,z.1,z.2]
    have strict : ∀ x ∈ Ioo (0:ℝ) 1, 0 < F x := by
      intro x hx
      have p := mul_pos (step_pos n) (mul_pos hx.1 (sub_pos.mpr hx.2))
      have q := nn x ⟨hx.1.le,hx.2.le⟩
      change 0 < f x + stepSize n*(x*(1-x))
      linarith
    have e := strict_positive_of_smooth L c bound pos P Z strict
    change 0 ≤ L (f+stepSize n • variance) at e
    simpa only [map_add,map_smul,smul_eq_mul] using e
  have l : Tendsto (fun n => L f + stepSize n*L variance) atTop (𝓝 (L f)) := by
    simpa only [zero_mul,add_zero] using tendsto_const_nhds.add (step_limit.mul_const (L variance))
  exact ge_of_tendsto' l h

/-- A nonnegative AC test dominating a positive multiple of variance
detects exactly the same vanishing discrepancies as the variance test. -/
theorem variance_iff (L : Functional) {C : ℝ} (c : 0 ≤ C)
    (bound : DerivativeBound L C) (pos : SmoothPositive L)
    {f : Test} (h : AC f) (z : ZeroBoundary f) {b : ℝ} (p : 0 < b)
    (lower : ∀ x ∈ Icc (0:ℝ) 1, b*variance x ≤ f x) :
    L variance = 0 ↔ L f = 0 :=
  ⟨fun v => zero_of_variance L c bound pos v h z,
    fun v => variance_of_zero L (positive_of_smooth L c bound pos) h z p lower v⟩

#print axioms positive_of_smooth
#print axioms variance_iff

end Lattice.LayerTransfer
