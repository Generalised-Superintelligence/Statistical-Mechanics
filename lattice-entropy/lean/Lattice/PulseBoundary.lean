module

public import Lattice.PulseRay

/-!
# The thermal boundary functional after subtracting the variance
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Real
open scoped Classical ContDiff
open Lattice.PulseKernel (edge jump value remainder)
open Lattice.Pulse (decay)
open Lattice.PulseBounds (Model)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.PulseLine (phi mass mass_nonneg)
open Lattice.PulseIntegral (total density majorant dominate)
open scoped RealInnerProductSpace Lattice.Symbol Lattice.Angular ENNReal
open UnitAddTorus
open Lattice.LevelChart (Coordinates lift)
open Lattice.ThresholdVariance (shift)
open Continuum.ThresholdBand (slope Chart)
open Continuum.Directions (Sphere)
open Lattice.PulseBand (sample scaled tails bounded)
open Lattice.PulseSlice (line major norm_scale slope_scale)
open Lattice.PulseTangent (linear shrink)
open Continuum.Directions (width unit)
open Lattice.LevelCold (normals)
open Lattice.Cooling (occupation)
open Lattice.PulseRay (average piece ray)
open Lattice.SampleDirection (boundary difference)
open Lattice.LayerTransfer (variance)
open Lattice.PulseConstant (correction)
open Continuum.GeometricExpansion (leading)
namespace Lattice.PulseBoundary

variable {F G : ℝ → ℝ → ℝ} {x s w q K α : ℝ}
variable {d : Type*} [Fintype d] {g : UnitAddTorus d → ℝ}
  {v : EuclideanSpace ℝ d} {T M : ℝ}
variable (a : Coordinates g)
variable {τ : Measure (Sphere (EuclideanSpace ℝ d))}
variable {f : ℝ → ℝ}

structure Ready (g : UnitAddTorus d → ℝ) (T : ℝ) (f : ℝ → ℝ) : Prop where
  pair : ∀ z : UnitAddTorus d,
    Integrable (fun x => WarmU.U f (occupation g 0 T x) (occupation g 0 T (x+z)))
  line : ∀ y, Integrable (WarmBoundary.density (occupation g 0 T) f y)
  surface : ∀ τ : Measure (Sphere (EuclideanSpace ℝ d)), IsFiniteMeasure τ →
    Integrable (WarmBoundary.directional (occupation g 0 T) f) τ

theorem ready (hg : ContDiff ℝ ∞ (lift g)) (ht : 0 < T)
    (hf : ∀ x ∈ Ioo (0:ℝ) 1, ContDiffAt ℝ 2 f x) : Ready g T f := by
  obtain ⟨ha,p,u,v,hu,hv,hr⟩ := WarmSmooth.thermal_data (μ := 0) hg ht
  have h := WarmCoefficient.first p
  have l := (hr 0).1.trans (hr 0).2
  have w : ∀ x ∈ Icc u v, ContDiffAt ℝ 2 f x :=
    fun x j => hf x ⟨hu.trans_le j.1,j.2.trans_lt hv⟩
  exact ⟨WarmBoundary.U_pair_integrable_of_smooth ha l w hr,
    WarmBoundary.density_integrable_of_smooth ha h l w hr,
    fun τ _ => WarmBoundary.directional_integrable_of_smooth ha h l w hr τ⟩

theorem entropy_ready (hg : ContDiff ℝ ∞ (lift g)) (ht : 0 < T) :
    Ready g T (entropy α) :=
  ready hg ht fun _ i => (WarmCosine.entropy_smooth α i).of_le
    (by norm_num [WarmCosine.smoothOrder])

theorem variance_ready (hg : ContDiff ℝ ∞ (lift g)) (ht : 0 < T) : Ready g T variance :=
  ready hg ht fun _ _ => by unfold variance;fun_prop

omit [Fintype d] in
theorem occupation_eq (g : UnitAddTorus d → ℝ) (ht : 0 < T) (z : UnitAddTorus d) :
    occupation g 0 T z = FlowLogistic.p (g z/T) := by
  simp [occupation,FlowLogistic.p,ht.ne']

theorem local_formula (ht : 0 < T) (e : Ready g T (entropy α)) (v : Ready g T variance)
    (y : Sphere (EuclideanSpace ℝ d)) (z : ℝ) :
    piece g (remainder α) T y z =
      (4*π*T)*(WarmBoundary.density (occupation g 0 T) (entropy α) y (T*z) -
        weight α*WarmBoundary.density (occupation g 0 T) variance y (T*z)) := by
  let u := Angular.rotate ((T*z) • (y:EuclideanSpace ℝ d))
  have j (k : UnitAddTorus d) :
      sample g (remainder α) T (z • (y:EuclideanSpace ℝ d)) k =
        WarmU.U (entropy α) (occupation g 0 T k) (occupation g 0 T (k+u)) -
        weight α*WarmU.U variance (occupation g 0 T k) (occupation g 0 T (k+u)) := by
    simp only [sample,PulseKernel.remainder,shift,value,smul_smul,occupation_eq g ht,u]
  rw [piece,scaled]
  simp_rw [j]
  rw [integral_sub (e.pair u) ((v.pair u).const_mul _),integral_const_mul]
  unfold WarmBoundary.density
  dsimp only [u]
  by_cases h : z = 0
  · simp [h]
  field_simp

theorem direction (ht : 0 < T) (e : Ready g T (entropy α)) (v : Ready g T variance)
    (y : Sphere (EuclideanSpace ℝ d)) :
    ray g (remainder α) T y =
      (4*π)*(WarmBoundary.directional (occupation g 0 T) (entropy α) y -
        weight α*WarmBoundary.directional (occupation g 0 T) variance y) := by
  let j := fun t => WarmBoundary.density (occupation g 0 T) (entropy α) y t -
    weight α*WarmBoundary.density (occupation g 0 T) variance y t
  have u : ray g (remainder α) T y = (4*π*T)*(∫ z, j (T*z)) := by
    rw [ray,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (local_formula ht e v y))
  rw [u,Measure.integral_comp_mul_left,smul_eq_mul,abs_inv,abs_of_pos ht]
  dsimp only [j]
  rw [integral_sub (e.line y) ((v.line y).const_mul _),integral_const_mul]
  unfold WarmBoundary.directional
  field_simp

variable [IsFiniteMeasure τ]

theorem formula (hg : ContDiff ℝ ∞ (lift g)) (ht : 0 < T) :
    difference τ g α T = average τ g (remainder α) T := by
  have e := entropy_ready (α := α) hg ht
  have v := variance_ready hg ht
  unfold PulseRay.average
  simp_rw [direction ht e v]
  rw [integral_const_mul,integral_sub (e.surface τ inferInstance)
    ((v.surface τ inferInstance).const_mul _),integral_const_mul,mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem identify (hg : ContDiff ℝ ∞ (lift g)) (hα : 0 < α) :
    Tendsto (difference τ g α) (𝓝[>] 0)
      (𝓝 (correction α * leading (normals a.σ a.S) ((2:ℝ≥0∞)⁻¹ • τ))) := by
  obtain ⟨_,_,h⟩ := PulseBounds.excess hα
  refine (PulseRay.area (τ := τ) a h hg).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with T ht
  exact (formula hg ht).symm

#print axioms identify

end Lattice.PulseBoundary
