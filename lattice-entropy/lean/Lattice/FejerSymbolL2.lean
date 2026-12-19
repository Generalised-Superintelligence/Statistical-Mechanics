module

public import Lattice.FejerSymbolBoxes
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Norm convergence of positive Fourier averaging

Parseval and dominated convergence for the squared Fourier coefficients
give convergence in the Hilbert space on the torus.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace Lattice.Symbol
open Lattice.Symbol

namespace Lattice.FejerSymbol

variable {d : Type*} [Fintype d]

/-- The Hilbert-space vector of an occupation. -/
def vector {a : UnitAddTorus d → ℝ} (ha : Occupation a) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  ha.lp.toLp _

lemma vector_coeff {a : UnitAddTorus d → ℝ} (ha : Occupation a) (h : d → ℤ) :
    mFourierCoeff (vector ha) h = coeff a h := by
  unfold coeff mFourierCoeff vector
  apply integral_congr_ae
  filter_upwards [ha.lp.coeFn_toLp] with t ht
  rw [ht]

private lemma norm_parseval (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    ‖f‖ ^ 2 = ∑' h, ‖mFourierCoeff f h‖ ^ 2 := by
  rw [(hasSum_sq_mFourierCoeff f).tsum_eq]
  have t := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at t
  simpa only [inner_self_eq_norm_sq] using t.symm

private lemma coeff_sub
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (h : d → ℤ) :
    mFourierCoeff (f-g) h = mFourierCoeff f h - mFourierCoeff g h := by
  simp only [← mFourierBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply]

private lemma norm_bound {a : UnitAddTorus d → ℝ} (ha : Occupation a) (n : ℕ) (h : d → ℤ) :
    ‖‖coeff (approx a n) h - coeff a h‖ ^ 2‖ ≤ ‖coeff a h‖ ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), approx_coefficient ha,
    show (weight n h:ℂ)*coeff a h-coeff a h = ((weight n h:ℂ)-1)*coeff a h by ring,
    norm_mul]
  have hw : ‖(weight n h:ℂ) - 1‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(weight_bounds n h).1],
      by linarith [(weight_bounds n h).2]⟩
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hw) 2

theorem L2_limit {a : UnitAddTorus d → ℝ} (ha : Occupation a) :
    Tendsto (fun n : ℕ => vector (approx_occupation ha n)) atTop (𝓝 (vector ha)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have summable : Summable (fun h : d → ℤ => ‖coeff a h‖ ^ 2) := by
    simpa only [vector_coeff ha] using (hasSum_sq_mFourierCoeff (vector ha)).summable
  have hsum : Tendsto
      (fun n : ℕ => ∑' h, ‖coeff (approx a n) h - coeff a h‖ ^ 2) atTop (𝓝 0) := by
    have q := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℕ))
      (g := fun _ : d → ℤ => (0:ℝ))
      summable (fun h => ?_) (Eventually.of_forall (norm_bound ha))
    · simpa using q
    · have t := ((coefficient_limit ha h).sub (tendsto_const_nhds (x := coeff a h))).norm.pow 2
      simpa using t
  have hsq : Tendsto (fun n => ‖vector (approx_occupation ha n) - vector ha‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [norm_parseval, coeff_sub, vector_coeff]
    exact hsum
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  convert h using 1
  · funext n
    dsimp [Function.comp_def]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · rw [Real.sqrt_zero]

#print axioms L2_limit

end Lattice.FejerSymbol
