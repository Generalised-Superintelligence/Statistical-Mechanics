module

public import Lattice.ColdCutoffEnvelope
public import Lattice.LatticeFourier

/-!
# The negative-mode Fourier series

The coefficient envelope gives an absolutely convergent series of
continuous torus functions. Its L² representative is the lifted
modulated cutoff, which identifies the series almost everywhere.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory UnitAddTorus
open scoped Classical ENNReal Lattice.Symbol
namespace Lattice.ColdCutoff

variable {d : Type*} [Fintype d]

theorem phase_continuous (t : Eucl d) : Continuous (phase t) := by
  unfold phase
  fun_prop

theorem phase_norm (t x : Eucl d) : ‖phase t x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem lifted_measurable (b : d → ℝ) {r : ℝ} (p : 0 < r) (t : Eucl d) :
    Measurable (lifted b p t) := by
  have m : Measurable (Wrapped.lift b) :=
    measurable_subtype_coe.comp (measurableEquivPiIoc b).measurable
  exact (((cutoff_smooth b p).continuous.measurable.comp m).complex_ofReal).mul
    ((phase_continuous t).measurable.comp ((PiLp.continuous_toLp 2 (fun _ : d => ℝ)).measurable.comp m))

theorem lifted_memLp (b : d → ℝ) {r : ℝ} (p : 0 < r) (t : Eucl d) :
    MemLp (lifted b p t) 2 volume := by
  apply MemLp.of_bound (lifted_measurable b p t).aestronglyMeasurable 1
  filter_upwards with k
  rw [lifted,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (cutoff_range b p _).1]
  exact (cutoff_range b p _).2

def liftedLp (b : d → ℝ) {r : ℝ} (p : 0 < r) (t : Eucl d) : LatticeFourier.Torus d :=
  (lifted_memLp b p t).toLp (lifted b p t)

theorem series_L2 (b : d → ℝ) {r : ℝ} (p : 0 < r) (t : Eucl d) :
    HasSum (fun h : d → ℤ => coefficient b p t h • mFourierLp 2 (-h)) (liftedLp b p t) := by
  have c (h : d → ℤ) :
      mFourierCoeff (liftedLp b p t) (-h) = coefficient b p t h := by
    rw [← torus_coefficient]
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards [(lifted_memLp b p t).coeFn_toLp] with k hk
    exact congrArg (fun x : ℂ => mFourier (-(-h)) k • x) hk
  have s := (Equiv.neg (d → ℤ)).hasSum_iff.mpr (hasSum_mFourier_series_L2 (liftedLp b p t))
  exact s.congr_fun fun h => by simp only [Function.comp_apply,Equiv.neg_apply,c]

theorem coefficient_summable (b : d → ℝ) {r : ℝ} (p : 0 < r) {t : Eucl d}
    (ht : ∀ i, t i ∈ Icc (-2:ℝ) 2) :
    Summable (fun h : d → ℤ => ‖coefficient b p t h‖) := by
  obtain ⟨w,wn,hs,co,_⟩ := envelope b p (q := 1) zero_lt_one
  have wsum : Summable w := by
    have s := hs
    simp only [Real.rpow_one] at s
    refine s.of_nonneg_of_le wn (fun h => ?_)
    exact le_mul_of_one_le_left (wn h) (by linarith [norm_nonneg (Crystal.latticeCast h)])
  exact wsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => co t h ht)

theorem series_continuous (b : d → ℝ) {r : ℝ} (p : 0 < r) {t : Eucl d}
    (ht : ∀ i, t i ∈ Icc (-2:ℝ) 2) :
    Summable (fun h : d → ℤ => coefficient b p t h • mFourier (-h)) :=
  (coefficient_summable b p ht).of_norm_bounded fun h => by
    rw [norm_smul,mFourier_norm,mul_one]

/-- The negative-mode Fourier sum agrees with the modulated cutoff
almost everywhere on the torus. The continuous series converges
absolutely, and its coefficients are the Euclidean integrals. -/
theorem series_ae (b : d → ℝ) {r : ℝ} (p : 0 < r) {t : Eucl d}
    (ht : ∀ i, t i ∈ Icc (-2:ℝ) 2) :
    (fun k => ∑' h : d → ℤ, coefficient b p t h * mFourier (-h) k) =ᵐ[volume]
      lifted b p t := by
  let F := ∑' h : d → ℤ, coefficient b p t h • mFourier (-h)
  have s := series_continuous b p ht
  have hL : HasSum (fun h : d → ℤ => coefficient b p t h • mFourierLp 2 (-h))
      (ContinuousMap.toLp 2 volume ℂ F) := by
    have u := (ContinuousMap.toLp 2 volume ℂ).hasSum s.hasSum
    simpa only [map_smul,mFourierLp] using u
  have eq := hL.unique (series_L2 b p t)
  have a := (ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure (UnitAddTorus d)))
    (𝕜 := ℂ) F)
  have e : (fun k => F k) =ᵐ[volume] lifted b p t := by
    exact a.symm.trans (eq ▸ (lifted_memLp b p t).coeFn_toLp)
  filter_upwards [e] with k hk
  rw [← hk,show F k = (∑' h : d → ℤ, coefficient b p t h • mFourier (-h)) k from rfl,
    ← ContinuousMap.tsum_apply s]
  simp only [ContinuousMap.smul_apply,smul_eq_mul]

#print axioms series_L2
#print axioms series_ae

end Lattice.ColdCutoff
