module

public import Lattice.CrossCoolingIncrement

/-! Uniform real-space comparison of averaged variance at two occupations. -/

@[expose] public section
noncomputable section
open Set MeasureTheory UnitAddTorus
open scoped Classical Pointwise ComplexConjugate RealInnerProductSpace Lattice.Symbol Lattice.Angular
open Lattice.Crystal Lattice.Surface Lattice.Symbol Lattice.Rescale Lattice.ConvexSample
open Lattice.Atoms
open Continuum.Cosine Continuum.DampedPair Continuum.CosineLaw
namespace Lattice.CrossCooling

theorem pair_swap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (r : ℝ) :
    pair μ ν r = pair ν μ r := by
  have h : Integrable (fun p : V × V => cost p.2 (r • p.1)) (μ.prod ν) :=
    Continuum.Cosine.bounded (by unfold cost; fun_prop) (fun _ => amount ..)
  unfold pair deficit
  rw [integral_integral_swap h]
  simp only [Continuum.Cosine.swap]

theorem angular_mass {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S : Set V} (m : MeasurableSet S) (fin : volume S < ⊤) :
    (Continuum.SpectralBody.angular S).real univ = volume.real S := by
  have h := Continuum.SpectralBody.formula m fin (f:=fun _ => (1:ℝ)) continuous_const
  simp only [integral_const,smul_eq_mul,mul_one] at h
  exact h.trans (Continuum.SpectralBody.total m fin)

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)} {a b : UnitAddTorus d → ℝ}

theorem average_difference (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (ha : Occupation a) (hb : Occupation b) {R : ℝ} (p : 0 < R) :
    |areaInv d R * Surface.average a (sites bnd R) -
      areaInv d R * Surface.average b (sites bnd R)| ≤
      2 * volume.real D * R * (∫ t, |a t-b t|) := by
  let ν := Continuum.SpectralBody.angular (region D)
  have m : MeasurableSet (region D) := (opened op).measurableSet
  have fin : volume (region D) < ⊤ := (size op.measurableSet).trans_lt bnd.measure_lt_top
  let _ : IsFiniteMeasure ν := Continuum.SpectralBody.spectral m fin
  let _ := Atoms.finite ha
  let _ := Atoms.finite hb
  rw [average_eq op bnd ha p,average_eq op bnd hb p,value,value]
  change |R*pair (spectrum a) ν R⁻¹ - R*pair (spectrum b) ν R⁻¹| ≤ _
  rw [pair_swap (spectrum a) ν,pair_swap (spectrum b) ν,← mul_sub,abs_mul,abs_of_pos p]
  unfold pair
  rw [← integral_sub (Continuum.Cosine.integral ν _ _) (Continuum.Cosine.integral ν _ _)]
  have hd : |∫ x, deficit (spectrum a) (R⁻¹ • x) - deficit (spectrum b) (R⁻¹ • x) ∂ν| ≤
      2 * (∫ t, |a t-b t|) * ν.real univ := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact deficit_difference ha hb _
  have v : ν.real univ = volume.real D := (angular_mass m fin).trans
    (congrArg ENNReal.toReal (size op.measurableSet))
  rw [v] at hd
  exact (mul_le_mul_of_nonneg_left hd p.le).trans (le_of_eq (by ring))

#print axioms average_difference

end Lattice.CrossCooling
