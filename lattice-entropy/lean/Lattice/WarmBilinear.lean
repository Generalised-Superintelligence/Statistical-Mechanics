module

public import Lattice.WarmMomentFourier
public import Continuum.AbsoluteCosine

@[expose] public section
noncomputable section

open MeasureTheory Set UnitAddTorus Real
open scoped Classical Lattice.Symbol Lattice.Angular ComplexConjugate RealInnerProductSpace
open Lattice.Symbol
namespace Lattice.WarmBilinear

variable {d : Type*} [Fintype d]

/-- Mixed increment in angular coordinates, with the one-turn Haar torus
and the normalization of the surface coefficient. -/
def density (g h : UnitAddTorus d → ℝ) (u : EuclideanSpace ℝ d) (t : ℝ) : ℝ :=
  (∫ x, (g x - g (x + Angular.rotate (t • u))) *
    (h x - h (x + Angular.rotate (t • u)))) / (4 * π * t^2)

def pairing (g h : UnitAddTorus d → ℝ) (k : d → ℤ) : ℝ :=
  (coeff g k * coeff h (-k)).re

def mode (g h : UnitAddTorus d → ℝ) (u : EuclideanSpace ℝ d) (k : d → ℤ) (t : ℝ) : ℝ :=
  (1/2) * pairing g h k * Continuum.AbsoluteCosine.test ⟪u, Atoms.vec k⟫ 0 t

theorem cross {g h : UnitAddTorus d → ℝ} (hg : Continuous g) (hh : Continuous h) :
    HasSum (fun k => (conj (coeff g k) * coeff h k).re) (∫ t, g t * h t) := by
  have gLp : MemLp (fun t => (g t : ℂ)) 2 (volume : Measure (UnitAddTorus d)) :=
    (Complex.continuous_ofReal.comp hg).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLp : MemLp (fun t => (h t : ℂ)) 2 (volume : Measure (UnitAddTorus d)) :=
    (Complex.continuous_ofReal.comp hh).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let f := gLp.toLp _
  let j := hLp.toLp _
  have c {v : UnitAddTorus d → ℝ} (m : MemLp (fun t => (v t : ℂ)) 2
      (volume : Measure (UnitAddTorus d))) :
      mFourierCoeff (⇑(m.toLp _)) = coeff v := by
    funext k
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with t ht
    rw [ht]
  have e : (∫ t, conj (f t) * j t) = (↑(∫ t, g t * h t : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [gLp.coeFn_toLp,hLp.coeFn_toLp] with t ht hu
    simp only [f,j,ht,hu,Complex.conj_ofReal,Complex.ofReal_mul]
  have hs := hasSum_prod_mFourierCoeff f j
  rw [e,c gLp,c hLp] at hs
  simpa only [RCLike.re_to_complex,Complex.ofReal_re] using RCLike.hasSum_re ℂ hs

theorem pairing_conj (g h : UnitAddTorus d → ℝ) (k : d → ℤ) :
    pairing g h k = (conj (coeff g k) * coeff h k).re := by
  rw [pairing, Symbol.hermitian]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

theorem phase_product (s : ℝ) :
    conj (Complex.exp ((s : ℂ) * Complex.I) - 1) *
      (Complex.exp ((s : ℂ) * Complex.I) - 1) = (2*(1-cos s) : ℝ) := by
  apply Complex.ext
  · simp only [map_sub, map_one, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero,
      Complex.ofReal_re]
    nlinarith [sin_sq_add_cos_sq s]
  · simp only [map_sub, map_one, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero,
      Complex.ofReal_im]
    ring

omit [Fintype d] in
theorem increment_continuous {g : UnitAddTorus d → ℝ} (hg : Continuous g)
    (v : UnitAddTorus d) : Continuous (WarmMoment.increment g v) := by
  unfold WarmMoment.increment
  fun_prop

theorem pointwise {g h : UnitAddTorus d → ℝ} (hg : Continuous g) (hh : Continuous h)
    (u : EuclideanSpace ℝ d) (t : ℝ) :
    HasSum (fun k => mode g h u k t) (density g h u t) := by
  let v := Angular.rotate (t • u)
  have gi : Integrable g := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable h := hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := cross (increment_continuous hg v) (increment_continuous hh v)
  have he : (∫ x, WarmMoment.increment g v x * WarmMoment.increment h v x) / (4 * π * t^2) =
      density g h u t := by
    unfold density
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [WarmMoment.increment, v]
      ring
  have H := (hs.mul_right (4*π*t^2)⁻¹)
  rw [← div_eq_mul_inv, he] at H
  apply H.congr_fun
  intro k
  rw [WarmMoment.coeff_increment gi, WarmMoment.coeff_increment hi,
    show mFourier k v = Complex.exp (((t * ⟪u, Atoms.vec k⟫ : ℝ) : ℂ) * Complex.I) by
      simp [v,Angular.angle,real_inner_smul_right,real_inner_comm u (Atoms.vec k)],
    map_mul]
  rw [show conj (Complex.exp (((t * ⟪u, Atoms.vec k⟫ : ℝ) : ℂ) * Complex.I) - 1) *
      conj (coeff g k) *
      ((Complex.exp (((t * ⟪u, Atoms.vec k⟫ : ℝ) : ℂ) * Complex.I) - 1) * coeff h k) =
      (conj (Complex.exp (((t * ⟪u, Atoms.vec k⟫ : ℝ) : ℂ) * Complex.I) - 1) *
      (Complex.exp (((t * ⟪u, Atoms.vec k⟫ : ℝ) : ℂ) * Complex.I) - 1)) *
      (conj (coeff g k) * coeff h k) by ring, phase_product]
  rw [mode, pairing_conj, Continuum.AbsoluteCosine.test]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  by_cases ht : t = 0
  · simp [ht]
  · field_simp
    ring

end Lattice.WarmBilinear
