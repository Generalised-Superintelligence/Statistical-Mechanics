module

public import Lattice.InsertionSpectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Spectral counting and an absolutely continuous scalar test

The integral of the derivative against the strict eigenvalue count gives the
finite spectral trace when the test vanishes at zero. Endpoint eigenvalues,
including one, are covered by the same integral.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Matrix
open scoped Classical
open Lattice.InsertionSpectrum
namespace Lattice.InsertionBound

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : Matrix ι ι ℂ}

def spectralTrace (hA : A.IsHermitian) (f : ℝ → ℝ) : ℝ :=
  ∑ i, f (hA.eigenvalues i)

theorem scalar_layer {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = ∫ t in Ioc 0 x, g t)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    f x = ∫ t in Ioc (0:ℝ) 1, (Iio x).indicator g t := by
  rw [hf x hx,integral_Ioc_eq_integral_Ioo,integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have e : Iio x ∩ Ioc (0:ℝ) 1 = Ioo 0 x := by
    ext t
    simp only [mem_inter_iff,mem_Ioo,mem_Iio,mem_Ioc]
    constructor
    · intro h
      exact ⟨h.2.1,h.1⟩
    · intro h
      exact ⟨h.2,h.1,h.2.le.trans hx.2⟩
  rw [e]

private theorem count_expansion (hA : A.IsHermitian) (g : ℝ → ℝ) (t : ℝ) :
    (count hA t : ℝ)* g t = ∑ i, (Iio (hA.eigenvalues i)).indicator g t := by
  have e : (count hA t : ℝ)* g t = ∑ i ∈ above hA t, g t := by
    rw [Finset.sum_const,nsmul_eq_mul,count]
  rw [e,above,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem layer_integrable (hA : A.IsHermitian) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc (0:ℝ) 1)) :
    IntegrableOn (fun t => (count hA t : ℝ)* g t) (Ioc (0:ℝ) 1) := by
  simp_rw [count_expansion hA g]
  exact integrable_finsetSum Finset.univ
    (fun i _ => hg.indicator measurableSet_Iio)

theorem trace_layer (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (hA' : ∀ i, hA.eigenvalues i ∈ Icc (0:ℝ) 1)
    (hg : IntegrableOn g (Ioc (0:ℝ) 1))
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = ∫ t in Ioc 0 x, g t) :
    spectralTrace hA f = ∫ t in Ioc (0:ℝ) 1, (count hA t : ℝ)* g t := by
  simp_rw [count_expansion hA g]
  rw [integral_finsetSum Finset.univ (fun i _ => hg.indicator measurableSet_Iio)]
  exact Finset.sum_congr rfl (fun i _ => scalar_layer hf (hA' i))

private theorem count_difference_integral (hA : A.IsHermitian) (e : κ ↪ ι) {f g : ℝ → ℝ}
    (hA' : ∀ i, hA.eigenvalues i ∈ Icc (0:ℝ) 1)
    (hB' : ∀ i, (hA.submatrix e).eigenvalues i ∈ Icc (0:ℝ) 1)
    (hg : IntegrableOn g (Ioc (0:ℝ) 1))
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = ∫ t in Ioc 0 x, g t) :
    spectralTrace hA f - spectralTrace (hA.submatrix e) f =
      ∫ t in Ioc (0:ℝ) 1, ((count hA t : ℝ) - count (hA.submatrix e) t) * g t := by
  rw [trace_layer hA hA' hg hf,trace_layer (hA.submatrix e) hB' hg hf,
    ← integral_sub (layer_integrable hA hg) (layer_integrable (hA.submatrix e) hg)]
  simp_rw [sub_mul]

/-- A principal compression changes the trace by at most its codimension
times the total variation of the test. -/
theorem matrix_bound (hA : A.IsHermitian) (e : κ ↪ ι) {f g : ℝ → ℝ}
    (hA' : ∀ i, hA.eigenvalues i ∈ Icc (0:ℝ) 1)
    (hB' : ∀ i, (hA.submatrix e).eigenvalues i ∈ Icc (0:ℝ) 1)
    (hg : IntegrableOn g (Ioc (0:ℝ) 1))
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = ∫ t in Ioc 0 x, g t) :
    |spectralTrace hA f - spectralTrace (hA.submatrix e) f| ≤
      ((Fintype.card ι-Fintype.card κ : ℕ):ℝ) * ∫ t in Ioc (0:ℝ) 1, |g t| := by
  let m := (Fintype.card ι-Fintype.card κ : ℕ)
  rw [count_difference_integral hA e hA' hB' hg hf,← Real.norm_eq_abs,
    ← integral_const_mul]
  have G : IntegrableOn (fun t => (m:ℝ)* |g t|) (Ioc (0:ℝ) 1) := hg.abs.const_mul m
  refine norm_integral_le_of_norm_le G (ae_of_all _ fun t => ?_)
  have lo : (count (hA.submatrix e) t : ℝ) ≤ (count hA t : ℝ) :=
    Nat.cast_le.mpr (count_mono hA e t)
  have hi : (count hA t : ℝ) ≤ (count (hA.submatrix e) t : ℝ) + (m:ℝ) := by
    exact_mod_cast count_upper hA e t
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr lo)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem matrix_single (hA : A.IsHermitian) (e : κ ↪ ι) {f g : ℝ → ℝ}
    (hs : Fintype.card ι = Fintype.card κ + 1)
    (hA' : ∀ i, hA.eigenvalues i ∈ Icc (0:ℝ) 1)
    (hB' : ∀ i, (hA.submatrix e).eigenvalues i ∈ Icc (0:ℝ) 1)
    (hg : IntegrableOn g (Ioc (0:ℝ) 1))
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = ∫ t in Ioc 0 x, g t) :
    |spectralTrace hA f - spectralTrace (hA.submatrix e) f| ≤
      ∫ t in Ioc (0:ℝ) 1, |g t| := by
  have h := matrix_bound hA e hA' hB' hg hf
  have z : Fintype.card ι - Fintype.card κ = 1 := by omega
  simpa only [z,Nat.cast_one,one_mul] using h

/-- The same total-variation bound holds after subtracting any scalar value
of the test at an occupation in the unit interval. -/
theorem matrix_single_centered (hA : A.IsHermitian) (e : κ ↪ ι) {f g : ℝ → ℝ}
    (hs : Fintype.card ι = Fintype.card κ + 1)
    (hA' : ∀ i, hA.eigenvalues i ∈ Icc (0:ℝ) 1)
    (hB' : ∀ i, (hA.submatrix e).eigenvalues i ∈ Icc (0:ℝ) 1)
    (hg : IntegrableOn g (Ioc (0:ℝ) 1))
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = ∫ t in Ioc 0 x, g t)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    |spectralTrace hA f - spectralTrace (hA.submatrix e) f - f z| ≤
      ∫ t in Ioc (0:ℝ) 1, |g t| := by
  rw [count_difference_integral hA e hA' hB' hg hf,scalar_layer hf hz,← Real.norm_eq_abs]
  have hDiff : IntegrableOn
      (fun t => ((count hA t : ℝ) - count (hA.submatrix e) t)* g t) (Ioc (0:ℝ) 1) := by
    simp_rw [sub_mul]
    exact (layer_integrable hA hg).sub (layer_integrable (hA.submatrix e) hg)
  rw [← integral_sub hDiff (hg.indicator measurableSet_Iio)]
  refine norm_integral_le_of_norm_le hg.abs (ae_of_all _ fun t => ?_)
  have h := interlace hA e hs t
  have lo : (0:ℝ) ≤ (count hA t : ℝ) - count (hA.submatrix e) t :=
    sub_nonneg.mpr (Nat.cast_le.mpr h.1)
  have hi : (count hA t : ℝ) - count (hA.submatrix e) t ≤ 1 := by
    have q : (count hA t : ℝ) ≤ (count (hA.submatrix e) t : ℝ)+1 := by exact_mod_cast h.2
    linarith
  let b := (count hA t : ℝ) - count (hA.submatrix e) t
  change ‖b* g t - (Iio z).indicator g t‖ ≤ |g t|
  rw [Real.norm_eq_abs]
  by_cases ht : t < z
  · rw [indicator_of_mem ht,← sub_one_mul,abs_mul]
    have q : |b-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [lo,hi])
    exact mul_le_of_le_one_left (abs_nonneg _) q
  · rw [indicator_of_notMem ht,sub_zero,abs_mul,abs_of_nonneg lo]
    exact mul_le_of_le_one_left (abs_nonneg _) hi

#print axioms matrix_bound
#print axioms matrix_single
#print axioms matrix_single_centered
end Lattice.InsertionBound
