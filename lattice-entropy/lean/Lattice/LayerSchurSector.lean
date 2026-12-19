module

public import Lattice.LayerSchurLimit
public import Continuum.MultiplierSeries
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Uniform sector bound for torus occupations

The multiplier representation allows the coercivity estimate to be
proved pointwise. No spectral approximation of the compressed operator
is needed for the half-space inverse.
-/

@[expose] public section
noncomputable section
open scoped lp ENNReal ComplexConjugate InnerProductSpace Classical
open Set Filter Topology MeasureTheory ContinuousLinearMap UnitAddTorus InnerProductSpace
open NormedSpace (exp)
namespace Lattice.LayerSchur

open SectorInverse Symbol LatticeFourier
open Continuum.Multipliers (Acts)
variable {d : Type*} [Fintype d]

theorem torus_exp_acts {A : Torus d →L[ℂ] Torus d} {f : UnitAddTorus d → ℂ}
    (h : Acts A f) : Acts (exp A) (fun t => Complex.exp (f t)) := by
  intro g
  have summation : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, (↑j.factorial:ℂ)⁻¹ • A^j) g)
      atTop (𝓝 (exp A g)) :=
    ((ContinuousLinearMap.apply ℂ (Torus d) g).continuous.tendsto _).comp
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).tendsto_sum_nat
  obtain ⟨s,hs,b⟩ := (tendstoInMeasure_of_tendsto_Lp summation).exists_seq_tendsto_ae
  have q (n : ℕ) := Continuum.MultiplierSeries.finite (fun j => Continuum.Multipliers.scale
    (Continuum.Multipliers.power h j) (↑j.factorial:ℂ)⁻¹) (Finset.range (s n)) g
  filter_upwards [b,ae_all_iff.2 q] with t l r
  refine tendsto_nhds_unique l ?_
  rw [Complex.exp_eq_exp_ℂ]
  refine Tendsto.congr' (Eventually.of_forall (fun n => ?_))
    ((((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (f t)).tendsto_sum_nat.comp
      hs.tendsto_atTop).mul_const (g t)) : Tendsto _ _ (𝓝 (exp (f t) * g t)))
  dsimp only [Function.comp_apply]
  simp only [r n,Finset.sum_apply,Pi.smul_apply,Pi.pow_apply]

theorem exp_transport {a : UnitAddTorus d → ℝ} (ha : Occupation a) (z : ℂ) (x : Space d) :
    toTorus d (exp (z • op ha) x) = exp (z • multiplier ha) (toTorus d x) := by
  let U := (toTorus d).toContinuousLinearEquiv.toContinuousLinearMap
  let A := z • op ha
  let B := z • multiplier ha
  have powers (n : ℕ) : U ((A^n) x) = (B^n) (U x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      change U (z • op ha ((A^n) x)) = z • multiplier ha ((B^n) (U x))
      rw [map_smul,← ih]
      change z • toTorus d (op ha ((A^n) x)) = z • multiplier ha (toTorus d ((A^n) x))
      rw [intertwine]
  have sA := U.hasSum ((ContinuousLinearMap.apply ℂ (Space d) x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A))
  have sB := (ContinuousLinearMap.apply ℂ (Torus d) (U x)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B)
  apply sA.unique
  apply sB.congr_fun
  intro n
  change U (((n.factorial:ℂ)⁻¹ • A^n) x) = ((n.factorial:ℂ)⁻¹ • B^n) (U x)
  rw [smul_apply,smul_apply,map_smul,powers]

theorem scalar_sector {z : ℂ} (hz : |z.im| < Real.pi) {p : ℝ} (hp : p ∈ Icc 0 1) :
    margin z ≤ (rotation z * Complex.exp (z*(p:ℂ))).re := by
  rw [rotation,← Complex.exp_add,Complex.exp_re]
  have re : ((-(z.im / 2):ℝ)*Complex.I + z*(p:ℂ)).re = z.re*p := by
    simp [Complex.add_re,Complex.mul_re]
  have im : ((-(z.im / 2):ℝ)*Complex.I + z*(p:ℂ)).im = z.im*(p-1/2) := by
    simp [Complex.add_im,Complex.mul_im]
    ring
  rw [re,im]
  have ex : min 1 (Real.exp z.re) ≤ Real.exp (z.re*p) := by
    by_cases h : 0 ≤ z.re
    · exact (min_le_left _ _).trans (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (mul_nonneg h hp.1))
    · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg (show 0 ≤ -z.re by linarith [lt_of_not_ge h]) (sub_nonneg.mpr hp.2)]))
  have absBound : |z.im*(p-1/2)| ≤ |z.im/2| := by
    have b : |p-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩
    rw [abs_mul,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    linarith [mul_le_mul_of_nonneg_left b (abs_nonneg z.im)]
  have lepi : |z.im/2| ≤ Real.pi := by
    rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    linarith [Real.pi_pos]
  have cosBound : Real.cos (z.im/2) ≤ Real.cos (z.im*(p-1/2)) := by
    simpa only [Real.cos_abs] using Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) lepi absBound
  rw [margin,mul_comm]
  exact mul_le_mul ex cosBound (cosine_positive hz).le (Real.exp_pos _).le

theorem exponential_sector {a : UnitAddTorus d → ℝ} (ha : Occupation a) {z : ℂ}
    (hz : |z.im| < Real.pi) : Sector (exp (z • op ha)) (rotation z) (margin z) := by
  refine ⟨rotation_norm z,margin_positive hz,fun x => ?_⟩
  let f := toTorus d x
  let g := exp (z • multiplier ha) f
  have act : g =ᵐ[volume] fun t => Complex.exp (z*(a t:ℂ))*f t :=
    torus_exp_acts (Continuum.Multipliers.scale (multiplier_acts ha) z) f
  have ir : Integrable (fun t => (⟪f t,((rotation z) • g) t⟫_ℂ).re) := by
    change Integrable (fun t => RCLike.re ⟪f t,((rotation z) • g) t⟫_ℂ)
    exact (L2.integrable_inner (𝕜 := ℂ) f ((rotation z) • g)).re
  have il : Integrable (fun t => margin z * ‖f t‖^2) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).const_mul _
  have inequality : ∀ᵐ t : UnitAddTorus d,
      margin z * ‖f t‖^2 ≤ (⟪f t,((rotation z) • g) t⟫_ℂ).re := by
    filter_upwards [Lp.coeFn_smul (rotation z) g,act] with t h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,RCLike.inner_apply,smul_eq_mul]
    rw [show rotation z*(Complex.exp (z*(a t:ℂ))*f t)*conj (f t) =
      (rotation z*Complex.exp (z*(a t:ℂ)))*(f t*conj (f t)) by ring]
    rw [RCLike.mul_conj,← RCLike.ofReal_pow]
    change margin z * ‖f t‖^2 ≤
      ((rotation z*Complex.exp (z*(a t:ℂ)))*((‖f t‖^2:ℝ):ℂ)).re
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (scalar_sector hz (ha.bounds t)) (sq_nonneg _)
  have h := integral_mono_ae il ir inequality
  rw [integral_const_mul,Continuum.HilbertRows.square] at h
  change margin z * ‖f‖^2 ≤ ∫ t, RCLike.re ⟪f t,((rotation z) • g) t⟫_ℂ at h
  rw [integral_re (L2.integrable_inner f ((rotation z) • g)),← L2.inner_def] at h
  rw [← (toTorus d).inner_map_map x,smul_apply,map_smul,exp_transport]
  change margin z * ‖toTorus d x‖^2 ≤ (⟪f,rotation z • g⟫_ℂ).re at h
  rw [(toTorus d).norm_map] at h
  exact h

theorem diagonal_isUnit {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (φ : (d → ℤ) →+ ℝ) {z : ℂ} (hz : |z.im| < Real.pi) :
    IsUnit (diagonal (SiteMask.mask (LayerFactor.strict φ)) (exp (z • op ha))) :=
  isUnit (sector_padded (exponential_sector ha hz)
    (ContinuousLinearMap.isSelfAdjoint_iff'.mp (SiteMask.selfAdjoint _))
    (SiteMask.square _) (margin_le_rotation hz))

/-- For a Fermi projection the counting exponential is the affine tilt. -/
theorem filled_exp {E : Set (UnitAddTorus d)} (m : MeasurableSet E) (z : ℂ) :
    exp (z • op (sea m)) = tilt (op (sea m)) z := by
  apply ContinuousLinearMap.ext
  intro x
  apply (toTorus d).injective
  rw [exp_transport]
  change exp (z • multiplier (sea m)) (toTorus d x) =
    toTorus d (x+(Complex.exp z-1) • op (sea m) x)
  rw [map_add,map_smul,intertwine]
  let f := toTorus d x
  let g := multiplier (sea m) f
  apply Lp.ext
  filter_upwards [torus_exp_acts (Continuum.Multipliers.scale (multiplier_acts (sea m)) z) f,
    multiplier_acts (sea m) f,Lp.coeFn_add f ((Complex.exp z-1) • g),
    Lp.coeFn_smul (Complex.exp z-1) g] with t he hm ha hs
  change exp (z • multiplier (sea m)) f t = (f+(Complex.exp z-1) • g) t
  rw [he,ha,Pi.add_apply,hs,Pi.smul_apply,Pi.smul_apply]
  change g t = (filled E t:ℂ)*f t at hm
  rw [hm]
  change Complex.exp (z*(filled E t:ℂ))*f t = f t+(Complex.exp z-1)*((filled E t:ℂ)*f t)
  by_cases ht : t ∈ E
  · simp only [filled,indicator_of_mem ht,Complex.ofReal_one,mul_one,one_mul]
    ring
  · simp [filled,ht]

/-- Exact layer elimination for every bounded occupation and every complex
parameter in the strip, including arbitrary real-valued lattice normals. -/
theorem elimination {a : UnitAddTorus d → ℝ} (ha : Occupation a)
    (φ : (d → ℤ) →+ ℝ) (z : ℂ) (hz : |z.im| < Real.pi) :
    SiteMask.mask (LayerFactor.layer φ) *
        Schur (SiteMask.mask (LayerFactor.strict φ)) (exp (z • op ha)) *
        SiteMask.mask (LayerFactor.layer φ) =
      SiteMask.mask (LayerFactor.layer φ) *
        exp (z • (SiteMask.mask (LayerFactor.layer φ) * op ha * SiteMask.mask (LayerFactor.layer φ))) *
        SiteMask.mask (LayerFactor.layer φ) :=
  limit_elimination ha φ z (rotation z) (margin z) (margin_le_rotation hz)
    (fun n => exponential_sector (FejerSymbol.approx_occupation ha n) hz)

/-- Strict half-space elimination in the zero-temperature counting operator. -/
theorem filled_elimination {E : Set (UnitAddTorus d)} (m : MeasurableSet E)
    (φ : (d → ℤ) →+ ℝ) (z : ℂ) (hz : |z.im| < Real.pi) :
    SiteMask.mask (LayerFactor.layer φ) *
        Schur (SiteMask.mask (LayerFactor.strict φ)) (tilt (op (sea m)) z) *
        SiteMask.mask (LayerFactor.layer φ) =
      SiteMask.mask (LayerFactor.layer φ) *
        exp (z • (SiteMask.mask (LayerFactor.layer φ) * op (sea m) * SiteMask.mask (LayerFactor.layer φ))) *
        SiteMask.mask (LayerFactor.layer φ) := by
  rw [← filled_exp m z]
  exact elimination (sea m) φ z hz

end Lattice.LayerSchur
