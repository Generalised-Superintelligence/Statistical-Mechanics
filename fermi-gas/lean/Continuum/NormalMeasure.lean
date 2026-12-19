module

public import Continuum.AngularMeasure

/-!
# Representing the first variation by a measure on directions

A basis controls the total masses of the weighted frequency measures.
Compactness then gives a single measure representing every directional
derivative. No regularity of a boundary or of a spectral density is used.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology ProbabilityTheory Set
open scoped RealInnerProductSpace
open Continuum.Cosine Continuum.ScaleSpectrum Continuum.DampedPair Continuum.CosineLaw
open Continuum.Directions Continuum.RayDeficit
open Continuum.CauchyPair Continuum.HeatTransfer
open Continuum.AngularMeasure
namespace Continuum.NormalMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [IsFiniteMeasure μ] {K R : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem basis_bound (u : Sphere E) :
    1 ≤ ∑ i, |⟪(u:E),stdOrthonormalBasis ℝ E i⟫| := by
  let b := stdOrthonormalBasis ℝ E
  have q := norm_sum_le (Finset.univ) (fun i => b.repr (u:E) i • b i)
  rw [b.sum_repr,unit] at q
  simpa only [norm_smul,Real.norm_eq_abs,b.norm_eq_one,mul_one,b.repr_apply_apply,
    real_inner_comm (u:E)] using q

theorem mass (ρ : FiniteMeasure (Sphere E)) :
    (ρ.mass:ℝ) ≤ ∑ i, width ρ (stdOrthonormalBasis ℝ E i) := by
  let b := stdOrthonormalBasis ℝ E
  have i := fun j => finite_width (ρ : Measure (Sphere E)) (b j)
  have q := integral_mono (integrable_const (μ := (ρ : Measure (Sphere E))) (1:ℝ))
    (integrable_finsetSum Finset.univ (fun j _ => i j)) (fun u => basis_bound u)
  rw [integral_const,smul_eq_mul,mul_one,measureReal_def,← FiniteMeasure.ennreal_mass,
    ENNReal.coe_toReal,integral_finsetSum _ (fun j _ => i j)] at q
  exact q

variable [Nontrivial E] (h : Profile μ K)
include h

theorem cluster :
    ∃ ρ, MapClusterPt ρ atTop (distribution μ) := by
  let b := stdOrthonormalBasis ℝ E
  choose V _ t using fun i => AngularMeasure.limit h (b i)
  have s := tendsto_finsetSum Finset.univ (fun i _ => t i)
  let B := (∑ i, V i)+1
  have e : ∀ᶠ R in atTop, (distribution μ R).mass ≤ B.toNNReal := by
    filter_upwards [s.eventually (gt_mem_nhds (show (∑ i, V i) < B by unfold B; linarith))] with R p
    exact NNReal.coe_le_coe.mp ((mass _).trans (p.le.trans (Real.le_coe_toNNReal B)))
  obtain ⟨ρ,_,q⟩ := IsCompact.exists_mapClusterPt
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (Sphere E) B.toNNReal) (f := atTop) (u := distribution μ) (le_principal_iff.mpr e)
  exact ⟨ρ,q⟩

theorem represents {ρ : FiniteMeasure (Sphere E)} (c : MapClusterPt ρ atTop (distribution μ)) :
    Models μ ρ K := by
  refine ⟨h.nonneg,h.shift,fun y => ?_⟩
  obtain ⟨V,w,t⟩ := AngularMeasure.limit h y
  let f : C(Sphere E, ℝ) := ⟨fun u => |⟪(u:E),y⟫|, by fun_prop⟩
  have u : Continuous (fun σ : FiniteMeasure (Sphere E) => width σ y) :=
    FiniteMeasure.continuous_integral_continuousMap f
  have t' : Tendsto (fun σ : FiniteMeasure (Sphere E) => width σ y)
      (map (distribution μ) atTop) (𝓝 V) := by
    rw [tendsto_map'_iff]
    exact t
  have z : ClusterPt (width ρ y) (𝓝 V) :=
    ClusterPt.map (f := fun σ : FiniteMeasure (Sphere E) => width (σ.toMeasure) y)
      (x := ρ) (lx := map (distribution μ) atTop) (ly := 𝓝 V) c u.continuousAt t'
  have e : width ρ y = V := eq_of_nhds_neBot z
  rw [e]
  simpa only [ray,one_smul,one_mul,one_pow,mul_one] using w 1 zero_lt_one

theorem exists_model :
    ∃ σ : Measure (Sphere E), IsFiniteMeasure σ ∧ Models μ σ K := by
  obtain ⟨ρ,c⟩ := cluster h
  exact ⟨ρ,inferInstance,represents h c⟩

end Continuum.NormalMeasure
