module

public import Continuum.LocalFibres

/-!
# From uniform estimates on normal lines to surface integrals
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Continuum.GraphAtlas (Atlas)
open Continuum.GraphTaylor (normal)
open Continuum.HeightIntegral (strip fibres)
open Continuum.GraphTube (tube Thin)
open Continuum.Band (Window)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.GraphWeights (Good Partition)
open Continuum.SurfacePatch (base direction jac weight)
open Continuum.GraphLayer (Layer width segment line)
open Continuum.LocalFibres (Fits portion)
open Continuum.GraphArea (area)
namespace Continuum.SurfaceTransfer

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

theorem single (r : 0 < R) (h : Good P f) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {M A : ℝ} {F : E → ℝ} {φ : Sphere E → ℝ},
    0 ≤ A → t*M ≤ A → Layer U R t M F → Continuous φ → Fits P R t F φ (B*A) →
      |(∫ z, f z * F z)/t - ∫ x, φ x ∂GraphArea.part P f| ≤ C*A := by
  obtain ⟨N,l⟩ := h.lip
  let K := 2*(N:ℝ)*(width P R)^2
  have k : 0 ≤ K := by unfold K;positivity
  refine ⟨(K+|B|)*volume.real (base P),by positivity,?_⟩
  have g : Tendsto (fun t : ℝ => t*width P R) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_right nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).mul_const (width P R))
  filter_upwards [self_mem_nhdsWithin,g.eventually (gt_mem_nhds P.pos)] with t u p
  intro M A F φ a b v i e
  obtain ⟨d,j⟩ := LocalFibres.integral v h (le_of_lt p)
  have q : IntegrableOn (fun y => weight P f y * φ (direction P y)) (base P) :=
    ((SurfacePatch.weight_cont P h).mul (i.comp_continuousOn (SurfacePatch.continuous P))).integrableOn_compact (SurfacePatch.compact P)
  rw [← j,GraphArea.integral h i,← integral_sub d.integrableOn q,← Real.norm_eq_abs]
  have m (y : E) (y' : y ∈ base P) :
      ‖portion P f F t y - weight P f y * φ (direction P y)‖ ≤ (K+|B|)*A := by
    rw [Real.norm_eq_abs,add_mul]
    exact (LocalFibres.comparison u v h (le_of_lt p) y' l r e).trans
      (add_le_add (mul_le_mul_of_nonneg_left b k) (mul_le_mul_of_nonneg_right (le_abs_self _) a))
  exact (norm_setIntegral_le_of_norm_le_const (SurfacePatch.compact P).measure_lt_top m).trans_eq
    (by ring)

theorem sum (a : Partition S) (v : Layer U R t M F) (k : t*R ≤ a.δ) :
    (∫ z, F z)/t = ∑ P ∈ S, (∫ z, a.w P z*F z)/t := by
  rw [← Finset.sum_div,← integral_finsetSum S (f := fun P z => a.w P z * F z)
    (fun P h => LocalFibres.product v (a.valid P h))]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  by_cases i : F z = 0
  · simp [i]
  obtain ⟨x,p,l⟩ := v.near z i
  dsimp only
  rw [← Finset.sum_mul,a.total z ⟨x,p,l.trans k⟩,one_mul]

theorem bound (a : Partition S) (r : 0 < R) (B : Patch U → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {M A : ℝ} {F : E → ℝ} {φ : Sphere E → ℝ},
    0 ≤ A → t*M ≤ A → Layer U R t M F → Continuous φ →
    (∀ P ∈ S, Fits P R t F φ (B P*A)) →
      |(∫ z, F z)/t - ∫ x, φ x ∂area a| ≤ C*A := by
  choose! c k h using fun P j => single r (a.valid P j) (B P)
  refine ⟨∑ P ∈ S, c P,Finset.sum_nonneg k,?_⟩
  have g : Tendsto (fun t : ℝ => t*R) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_right nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).mul_const R)
  filter_upwards [g.eventually (gt_mem_nhds a.pos), (eventually_all_finset S).mpr h] with t p w
  intro M A F φ j l v i e
  rw [sum a v (le_of_lt p),area,integral_finsetSum_measure
    (fun P q => GraphArea.integrable (a.valid P q) i),← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun P q => w P q j l v i (e P q)))

end Continuum.SurfaceTransfer
