module

public import Continuum.FourierPairing
public import Continuum.RenyiTrace

/-!
# Exchanging the spatial and frequency sets

The squared Fourier pairings of two eigenbases form a coupling
between the two lists of eigenvalues. Its mass lies on pairs of
equal levels. Reweighting by f(t)/t compares arbitrary spectral
traces that vanish at zero, without dividing by a spectral gap.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set FourierTransform Filter Topology
open scoped ComplexConjugate InnerProductSpace FourierTransform Pointwise
open Continuum.FiniteKernel Continuum.KernelProduct Continuum.CountKernel
open Continuum.FourierRows ContinuousLinearMap
open Continuum.FourierTrace
open Continuum.FermiSpectrum Continuum.SpectralAction Continuum.Renyi
open Continuum.FourierPairing Continuum.RenyiTrace
namespace Continuum.FourierDuality

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D Γ : Set E}
variable {d : volume D < ⊤} {g : volume Γ < ⊤}
variable {f : ℝ → ℝ} {α : ℝ}
variable (s : Decomposition d g) (t : Decomposition g d)

def weight (f : ℝ → ℝ) (i : s.I) (j : t.I) :=
  f (s.level i) / s.level i * ‖entry d g (s.basis i) (t.basis j)‖^2

theorem balance (f : ℝ → ℝ) (i : s.I) (j : t.I) :
    weight s t f i j = weight t s f j i := by
  rw [weight,weight,FourierPairing.swap g d]
  by_cases p : s.level i = t.level j
  · rw [p]
  rw [separate d g (s.eigen i) (t.eigen j) p]
  simp

theorem rows (z : f 0 = 0) (i : s.I) :
    HasSum (weight s t f i) (f (s.level i)) := by
  have q := (HilbertRows.parseval t.basis (star (transform d g (s.basis i)))).mul_left
    (f (s.level i) / s.level i)
  have e := Complex.ofReal_inj.mp (eigenvalue d g (s.basis.orthonormal.norm_eq_one i) (s.eigen i))
  rw [FourierPairing.length,← e] at q
  have l : f (s.level i) / s.level i * s.level i = f (s.level i) := by
    by_cases p : s.level i = 0
    · simp [p,z]
    exact div_mul_cancel₀ _ p
  rw [l] at q
  exact q

theorem transport (h : Admissible f) (z : f 0 = 0) : total s f = total t f := by
  let w : s.I × t.I → ℝ := Function.uncurry (weight s t f)
  obtain ⟨u,v⟩ := bounds s h
  have p : 0 ≤ w := fun ⟨i,j⟩ => mul_nonneg
    (div_nonneg (u i) (s.interval i).1) (sq_nonneg _)
  have q : Summable w := (summable_prod_of_nonneg p).mpr
    ⟨fun i => (rows s t z i).summable,v.congr (fun i => (rows s t z i).tsum_eq.symm)⟩
  calc
    _ = ∑' i, ∑' j, weight s t f i j := tsum_congr (fun i => (rows s t z i).tsum_eq.symm)
    _ = ∑' j, ∑' i, weight s t f i j := (Summable.tsum_comm (f := weight s t f) q).symm
    _ = ∑' j, ∑' i, weight t s f j i := tsum_congr fun j => tsum_congr fun i => balance s t f i j
    _ = _ := tsum_congr fun j => (rows t s z j).tsum_eq

theorem endpoint (p : 0 < α) : entropy α 0 = 0 := by
  simp [entropy,Real.zero_rpow p.ne']

theorem exchange (a : MeasurableSet D) (bd : Bornology.IsBounded D)
    (m : MeasurableSet Γ) (bg : Bornology.IsBounded Γ) (p : 0 < α) (r : ℝ) :
    Measures (D := D) (Γ := Γ) bd.measure_lt_top bg.measure_lt_top (entropy α) r ↔
    Measures (D := Γ) (Γ := D) bg.measure_lt_top bd.measure_lt_top (entropy α) r := by
  obtain ⟨x⟩ := exists_decomposition a bd m bg
  obtain ⟨y⟩ := exists_decomposition m bg a bd
  have w := transport x y (admissible p) (endpoint p)
  unfold total at w
  constructor
  · intro q
    rw [← (sum_eq x q).tsum_eq]
    exact w.symm ▸ measured y (admissible p)
  intro q
  rw [← (sum_eq y q).tsum_eq]
  exact w ▸ measured x (admissible p)

end Continuum.FourierDuality
