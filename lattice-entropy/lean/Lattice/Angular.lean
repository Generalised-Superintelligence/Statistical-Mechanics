module

public import Lattice.Atoms

/-!
# Translation on the Brillouin torus

The occupation is periodic in turns. A vector supplied to the
cosine transform is an angular displacement.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real UnitAddTorus
open scoped Pointwise ComplexConjugate RealInnerProductSpace
open Lattice.Crystal Lattice.Sampling Lattice.Symbol Lattice.Surface
open Lattice.Rescale Lattice.ConvexSample Continuum.Dilation Continuum.Cosine
open Continuum.SpectralBody Continuum.ScaleSpectrum Continuum.CosineLaw
open Lattice.Atoms
namespace Lattice.Angular

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a : UnitAddTorus d → ℝ}

scoped instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

def wrap (x : d → ℝ) : UnitAddTorus d := fun i => x i

def turn (x : EuclideanSpace ℝ d) := (2*π)⁻¹ • x.ofLp

def rotate (x : EuclideanSpace ℝ d) := wrap (turn x)

def move (a : UnitAddTorus d → ℝ) (v : UnitAddTorus d) (t : UnitAddTorus d) := a (t+v)

omit [Fintype d] in
theorem add (x y : d → ℝ) : wrap (x+y) = wrap x + wrap y := rfl

omit [Fintype d] in
theorem add_angle (x y : EuclideanSpace ℝ d) : rotate (x+y) = rotate x + rotate y := by
  rw [rotate,turn,WithLp.ofLp_add,smul_add,add]
  rfl

omit [Fintype d] in
theorem valid (ha : Occupation a) (v : UnitAddTorus d) : Occupation (move a v) :=
  ⟨ha.meas.comp (measurable_id.add_const _),fun _ => ha.bounds _⟩

theorem angle (h : d → ℤ) (x : EuclideanSpace ℝ d) :
    mFourier h (rotate x) = Complex.exp ((⟪vec h,x⟫:ℝ)*Complex.I) := by
  simp only [mFourier,ContinuousMap.coe_mk,rotate,wrap,turn,Pi.smul_apply,smul_eq_mul,
    fourier_coe_apply,← Complex.exp_sum,vec,PiLp.inner_apply,
    Complex.ofReal_sum,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (↑(x.ofLp i * (h i:ℝ)):ℂ)*Complex.I
  push_cast
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp

theorem character (h : d → ℤ) (t v : UnitAddTorus d) :
    mFourier (-h) (t + -v) = mFourier h v * mFourier (-h) t := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.neg_apply,Pi.add_apply,
    fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,neg_smul_neg,
    Finset.prod_mul_distrib]
  rw [mul_comm]

theorem translate (a : UnitAddTorus d → ℝ) (h : d → ℤ) (v : UnitAddTorus d) :
    coeff (move a v) h = mFourier h v * coeff a h := by
  unfold coeff mFourierCoeff
  rw [← integral_add_right_eq_self _ (-v)]
  simp only [character,move,neg_add_cancel_right,smul_eq_mul,mul_assoc,integral_const_mul]

theorem cross {b : UnitAddTorus d → ℝ} (ha : Occupation a) (hb : Occupation b) :
    HasSum (fun h => (conj (coeff a h) * coeff b h).re) (∫ t, a t * b t) := by
  let f := ha.lp.toLp _
  let g := hb.lp.toLp _
  have c {u : UnitAddTorus d → ℝ} (k : Occupation u) :
      mFourierCoeff (⇑(k.lp.toLp _)) = coeff u := by
    funext h
    apply integral_congr_ae
    filter_upwards [k.lp.coeFn_toLp] with t ht
    rw [ht]
  have e : (∫ t, conj (f t) * g t) = (↑(∫ t, a t * b t : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ha.lp.coeFn_toLp,hb.lp.coeFn_toLp] with t ht hu
    simp only [f,g,ht,hu,Complex.conj_ofReal,Complex.ofReal_mul]
  have h := hasSum_prod_mFourierCoeff f g
  rw [e,c ha,c hb] at h
  simpa only [RCLike.re_to_complex,Complex.ofReal_re] using RCLike.hasSum_re ℂ h

theorem autocorrelation (ha : Occupation a) (x : EuclideanSpace ℝ d) :
    HasSum (fun h => Sampling.weight (coeff a) h * cos ⟪vec h,x⟫)
      (∫ t, a t * a (t+rotate x)) := by
  apply (cross ha (valid ha (rotate x))).congr_fun
  intro h
  rw [translate,angle,← mul_assoc,mul_comm (conj _),mul_assoc,mul_comm (conj _),Complex.mul_conj]
  simp only [Sampling.weight,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem deficit_formula (ha : Occupation a) (x : EuclideanSpace ℝ d) :
    deficit (spectrum a) x = (∫ t, a t ^ 2) - ∫ t, a t * a (t+rotate x) := by
  rw [deficit,evaluate ha (f := fun y => cost y x) (by unfold cost; fun_prop) (fun _ => amount ..)]
  have h := (parseval ha).sub (autocorrelation ha x)
  simpa only [cost,mul_sub,mul_one,Pi.sub_apply] using h.tsum_eq

end Lattice.Angular
