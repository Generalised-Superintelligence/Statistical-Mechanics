module

public import Lattice.ColdFrameSpectrum
public import Lattice.Gram
public import Lattice.SiteTraceMatrix

@[expose] public section

noncomputable section
open MeasureTheory Set UnitAddTorus ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace
open Lattice.Symbol Lattice.Crystal

namespace Lattice.WarmJensen

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

def probe (E : Finset (d → ℤ)) (v : EuclideanSpace ℂ E) (t : UnitAddTorus d) : ℂ :=
  ∑ j : E, v j * mFourier (-j.1) t

def density (E : Finset (d → ℤ)) (v : EuclideanSpace ℂ E) (t : UnitAddTorus d) : ℝ :=
  ‖probe E v t‖ ^ 2

theorem density_nonneg (E : Finset (d → ℤ)) (v : EuclideanSpace ℂ E) (t : UnitAddTorus d) :
    0 ≤ density E v t := sq_nonneg _

theorem density_continuous (E : Finset (d → ℤ)) (v : EuclideanSpace ℂ E) : Continuous (density E v) := by
  unfold density probe
  apply Continuous.pow
  apply Continuous.norm
  exact continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (mFourier (-j.1)).continuous)

theorem integrable_density_mul (E : Finset (d → ℤ)) (v : EuclideanSpace ℂ E)
    {f : UnitAddTorus d → ℝ} (hf : Integrable f) : Integrable (fun t ↦ f t * density E v t) := by
  have hc := density_continuous E v
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  simpa only [mul_comm] using hf.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun t ↦ hD t (Set.mem_univ _))

theorem norm_fourier_apply (h : d → ℤ) (t : UnitAddTorus d) : ‖mFourier h t‖ = 1 := by
  simp only [mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod, Circle.norm_coe, Finset.prod_const_one]

/-- Completeness of the eigenvector basis gives a pointwise partition
of the finite Fourier density, independently of the occupation. -/
theorem sum_density (E : Finset (d → ℤ)) (v : OrthonormalBasis E ℂ (EuclideanSpace ℂ E))
    (t : UnitAddTorus d) : ∑ i, density E (v i) t = E.card := by
  let k : EuclideanSpace ℂ E := WithLp.toLp 2 (fun j ↦ conj (mFourier (-j.1) t))
  have hp (i : E) : probe E (v i) t = inner ℂ k (v i) := by
    rw [probe, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp [k, RCLike.inner_apply]
  simp_rw [density, hp, norm_inner_symm k]
  rw [v.sum_sq_norm_inner_right, EuclideanSpace.norm_sq_eq]
  simp [k, norm_fourier_apply]

/-- The weighted Fourier synthesizer represents the same density as the
ordinary finite Fourier sum multiplied by the square root of the symbol. -/
theorem synth_ae (ha : Occupation a) (E : Finset (d → ℤ)) (v : EuclideanSpace ℂ E) :
    (ColdFrame.synth (fun j : E ↦ Gram.vector ha j.1) v : UnitAddTorus d → ℂ) =ᵐ[volume]
      fun t ↦ (Real.sqrt (a t) : ℂ) * probe E v t := by
  rw [ColdFrame.synth_apply]
  let f (j : E) := v j • Gram.vector ha j.1
  have ht (j : E) : (f j : UnitAddTorus d → ℂ) =ᵐ[volume] fun t ↦ v j * Gram.wave a j.1 t := by
    filter_upwards [Lp.coeFn_smul (v j) (Gram.vector ha j.1), (Gram.square_integrable ha j.1).coeFn_toLp]
      with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, Gram.vector, h2]
  have hall := ae_all_iff.mpr ht
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f, hall] with t hs h
  change (∑ j : E, f j) t = _
  rw [hs, Finset.sum_apply, probe, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h j, Gram.wave]
  ring

theorem weighted_norm (ha : Occupation a) (E : Finset (d → ℤ)) (v : EuclideanSpace ℂ E) :
    (∫ t, a t * density E v t) = ‖ColdFrame.synth (fun j : E ↦ Gram.vector ha j.1) v‖ ^ 2 := by
  let w := ColdFrame.synth (fun j : E ↦ Gram.vector ha j.1) v
  have he : inner ℂ w w = (↑(∫ t, a t * density E v t) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [synth_ae ha E v] with t ht
    change inner ℂ (w t) (w t) = _
    rw [ht, inner_self_eq_norm_sq_to_K]
    have hn : ‖(Real.sqrt (a t) : ℂ) * probe E v t‖ ^ 2 = a t * density E v t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (ha.bounds t).1]
      rfl
    change (Complex.ofReal ‖(Real.sqrt (a t) : ℂ) * probe E v t‖)^2 = Complex.ofReal (a t * density E v t)
    rw [← Complex.ofReal_pow]
    exact congrArg Complex.ofReal hn
  have hr := congrArg Complex.re he
  have hn : (inner ℂ w w).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  rw [Complex.ofReal_re, hn] at hr
  exact hr.symm

end Lattice.WarmJensen
