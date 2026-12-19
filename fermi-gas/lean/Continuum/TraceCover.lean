module

public import Continuum.PowerComparison

/-!
# Fractional trace bound for a finite cover by positive operators
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.GramSeries (quad mass)
open Continuum.PositiveTrace (Spectrum)
open Continuum.LevelCount (above count)
open scoped Classical
namespace Continuum.TraceCover

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {ι : Type*} {F : ι → G →L[ℂ] G} (t : ∀ i, Spectrum (F i))
  (T : ι → H →L[ℂ] G) {q : ℝ}

abbrev Index := Σ i, (t i).I
def vector (k : Index t) : H :=
  (↑(Real.sqrt ((t k.1).level k.2)):ℂ) • adjoint (T k.1) ((t k.1).basis k.2)

theorem estimate (u : ∀ i, ‖T i‖ ≤ 1) (k : Index t) :
    mass (vector t T) k ≤ (t k.1).level k.2 := by
  have v := (adjoint (T k.1)).le_opNorm ((t k.1).basis k.2)
  rw [adjoint.norm_map,(t k.1).basis.orthonormal.norm_eq_one,mul_one] at v
  rw [mass,vector,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt ((t k.1).positive _)]
  exact mul_le_of_le_one_right ((t k.1).positive _) (pow_le_one₀ (norm_nonneg _) (v.trans (u _)))

theorem pieces (i : ι) (x : H) :
    HasSum (fun j => ‖⟪vector t T ⟨i,j⟩,x⟫_ℂ‖^2) (quad (F i) (T i x)) := by
  refine ((t i).form (T i x)).congr_fun fun j => ?_
  simp only [vector,inner_smul_left,adjoint_inner_left,Complex.conj_ofReal,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt ((t i).positive j)]

variable [Fintype ι]

theorem finite (u : ∀ i, ‖T i‖ ≤ 1) : Summable (mass (vector t T)) := by
  have z : Summable (fun k : Index t => (t k.1).level k.2) :=
    (summable_sigma_of_nonneg (f := fun k : Index t => (t k.1).level k.2)
      (fun k => (t k.1).positive k.2)).mpr
      ⟨fun i => (t i).finite,(hasSum_fintype _).summable⟩
  exact z.of_nonneg_of_le (fun _ => sq_nonneg _) (estimate t T u)

theorem form (u : ∀ i, ‖T i‖ ≤ 1) (x : H) :
    quad (GramSeries.op (vector t T)) x = ∑ i, quad (F i) (T i x) := by
  have p := GramSeries.form (finite t T u) x
  rw [← p.tsum_eq,p.summable.tsum_sigma,tsum_fintype]
  exact Finset.sum_congr rfl (fun i _ => (pieces t T i x).tsum_eq)

/-- This form applies to overlapping covers. No disjointness is needed. -/
theorem bound (s : Spectrum A) (u : ∀ i, ‖T i‖ ≤ 1)
    (h : ∀ x, quad A x ≤ ∑ i, quad (F i) (T i x))
    (a : 0 < q) (b : q < 1) (d : ∀ i, Summable (fun j => (t i).level j ^ q)) :
    Summable (fun j => s.level j ^ q) ∧
    (∑' j, s.level j ^ q) ≤ ∑ i, ∑' j, (t i).level j ^ q := by
  have l (x : H) : quad A x ≤ quad (GramSeries.op (vector t T)) x := by
    rw [form t T u]
    exact h x
  have z : Summable (fun k : Index t => (t k.1).level k.2 ^ q) :=
    (summable_sigma_of_nonneg (f := fun k : Index t => (t k.1).level k.2 ^ q)
      (fun k => Real.rpow_nonneg ((t k.1).positive k.2) q)).mpr
      ⟨d,(hasSum_fintype _).summable⟩
  have m (k : Index t) : 0 ≤ mass (vector t T) k := sq_nonneg _
  have v (k : Index t) : mass (vector t T) k ^ q ≤ (t k.1).level k.2 ^ q :=
    Real.rpow_le_rpow (m k) (estimate t T u k) a.le
  have w : Summable (fun k => mass (vector t T) k ^ q) :=
    z.of_nonneg_of_le (fun k => Real.rpow_nonneg (m k) q) v
  obtain ⟨n,j⟩ := PowerComparison.moments s.finite s.positive (finite t T u)
    m (fun _ r => CappedTrace.bound s (finite t T u) l r) a b w
  refine ⟨n,j.trans ((w.tsum_le_tsum v z).trans ?_)⟩
  rw [z.tsum_sigma,tsum_fintype]

end Continuum.TraceCover
