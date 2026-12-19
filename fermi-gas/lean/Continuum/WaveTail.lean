module

public import Continuum.WaveMoments
public import Continuum.PowerTail

/-!
# Plane-wave tails on bounded regions

Use the Taylor polynomial only on the support of the integration
measures. Neither region needs a regular boundary.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace
open Continuum.FourierTrace Continuum.FourierRows Continuum.TaylorBound
open Continuum.WaveWords Continuum.CountKernel Continuum.FiniteTail
namespace Continuum.WaveTail

theorem norm_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (f : Lp ℂ 2 μ) {B : ℝ} (p : 0 ≤ B) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    ‖f‖ ≤ Real.sqrt (μ.real univ)*B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt measureReal_nonneg,← HilbertRows.square]
  have k := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have j := integral_mono_ae k (integrable_const (B^2))
    (h.mono fun x u => pow_le_pow_left₀ (norm_nonneg _) u 2)
  rwa [integral_const,smul_eq_mul] at j

theorem pair_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (f : Lp ℂ 2 μ) {k : X → ℂ} (m : Measurable k) {B : ℝ} (p : 0 ≤ B)
    (h : ∀ᵐ x ∂μ, ‖k x‖ ≤ B) :
    ‖∫ x, k x * f x ∂μ‖ ≤ Real.sqrt (μ.real univ)*B*‖f‖ := by
  have r : MemLp (fun x => conj (k x)) 2 μ :=
    MemLp.of_bound (by fun_prop) B (h.mono fun x u => by rw [RCLike.norm_conj]; exact u)
  have v : ∀ᵐ x ∂μ, ‖r.toLp _ x‖ ≤ B := by
    filter_upwards [r.coeFn_toLp,h] with x w q
    rwa [w,RCLike.norm_conj]
  have t : (∫ x, k x * f x ∂μ) = inner ℂ (r.toLp _) f := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [r.coeFn_toLp] with x w
    rw [RCLike.inner_apply,w,starRingEnd_self_apply,mul_comm]
  rw [t]
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (norm_bound _ p v) (norm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}
variable {r R S : ℝ} {n : ℕ}

def remainder (n : ℕ) (p x : E) := wave p x -
  (↑(Real.sqrt (unitMass E)):ℂ) * series (argument p x) n

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem error (a : 0 < r) (b : r < 1) {p x : E} (w : ‖x‖ ≤ R) (v : ‖p‖ ≤ S) (n : ℕ) :
    ‖remainder n p x‖ ≤ Real.sqrt (unitMass E) * Real.exp (S*R/r) * r^n := by
  have z : ‖argument p x‖ ≤ S*R := by
    rw [argument,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_neg]
    exact (abs_real_inner_le_norm ..).trans
      (mul_le_mul v w (norm_nonneg _) ((norm_nonneg _).trans v))
  rw [remainder,wave,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (geometric _ z a b n) (Real.sqrt_nonneg _)

variable (d : MeasurableSet D) (bd : Bornology.IsBounded D)
include d bd

theorem residual (f : Space D) (z : ∀ w : Word E n, inner ℂ (test d bd n w) f = 0) (p : E) :
    (∫ x in D, wave p x * f x) = ∫ x in D, remainder n p x * f x := by
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr bd.measure_lt_top.ne
  have i : Integrable (fun x => wave p x * f x) (volume.restrict D) :=
    ((Lp.memLp f).integrable (by norm_num)).bdd_mul (FiniteKernel.section_m FourierRows.bounded p).aestronglyMeasurable
      (ae_of_all _ fun x => (amplitude p x).le)
  obtain ⟨j,v⟩ := WaveMoments.cancel f d bd z p
  simp only [remainder,sub_mul,mul_assoc]
  rw [integral_sub i (j.const_mul _),integral_const_mul,v,mul_zero,sub_zero]

theorem pointwise (f : Space D) (z : ∀ w : Word E n, inner ℂ (test d bd n w) f = 0)
    (a : 0 < r) (b : r < 1) (w : ∀ x ∈ D, ‖x‖ ≤ R) {p : E} (v : ‖p‖ ≤ S) :
    ‖∫ x in D, wave p x * f x‖ ≤ Real.sqrt (volume.real D) *
      (Real.sqrt (unitMass E) * Real.exp (S*R/r) * r^n) * ‖f‖ := by
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr bd.measure_lt_top.ne
  rw [residual d bd f z p,← measureReal_restrict_apply_univ]
  refine pair_bound f ?_ (by positivity) ?_
  · apply Continuous.measurable
    unfold remainder wave phase series argument
    fun_prop
  · filter_upwards [ae_restrict_mem d] with x j
    exact error a b (w x j) v n

variable (m : MeasurableSet Γ) (bg : Bornology.IsBounded Γ)
include m bg

theorem rapid :
    Rapid (transform bd.measure_lt_top bg.measure_lt_top) (Module.finrank ℝ E + 1) := by
  intro r a b
  obtain ⟨R,w⟩ := bd.exists_norm_le
  obtain ⟨S,v⟩ := bg.exists_norm_le
  let B := Real.sqrt (unitMass E) * Real.exp (S*R/r)
  let C := Real.sqrt (volume.real Γ) * Real.sqrt (volume.real D) * B
  have l : 0 ≤ B := by unfold B; positivity
  refine ⟨C,by unfold C; positivity,fun n => ?_⟩
  apply by_vectors (test d bd n) (card n)
  intro f z
  let _ : IsFiniteMeasure (volume.restrict Γ) := isFiniteMeasure_restrict.mpr bg.measure_lt_top.ne
  refine (norm_bound _ (show 0 ≤ Real.sqrt (volume.real D) * (B*r^n) * ‖f‖ by positivity)
    ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem m,integral_form bd.measure_lt_top bg.measure_lt_top f] with p hp eq
    rw [eq]
    exact pointwise d bd f z a b w (v p hp)
  rw [measureReal_restrict_apply_univ]
  unfold C
  ring

theorem compact : IsCompactOperator (transform bd.measure_lt_top bg.measure_lt_top) :=
  FiniteTail.compact (rapid d bd m bg)

theorem compact_gram : IsCompactOperator (FourierTrace.correlation bd.measure_lt_top bg.measure_lt_top) :=
  (compact d bd m bg).clm_comp (ContinuousLinearMap.adjoint
    (transform bd.measure_lt_top bg.measure_lt_top))

end Continuum.WaveTail
