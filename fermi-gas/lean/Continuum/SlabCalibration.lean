module

public import Continuum.SlabLimit

/-!
# The planar density is the large-width limit of the slab excess
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory Function
open scoped Classical InnerProductSpace ENNReal Pointwise
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin)
open Continuum.Band (Window move)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Directions (Sphere)
open Continuum.WindowVariation (Variation)
open Continuum.Rectangles (box)
open Continuum.PlaneMask (mask below)
open Continuum.TwoFaces (flip pair total)
open Continuum.MixedWindow (Cuts combined)
open Continuum.UniformMixed (Gap)
open Continuum.MixedSlice (diff remainder)
open Continuum.MixedBound (Control)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.WidthOperator (Valid applyAll slope delta)
open Continuum.WidthChange (Curvature second)
open Continuum.AxisSection (axis sectionValue)
open Continuum.NormalMix (energy)
open Continuum.FaceScale (density)
open Continuum.SlabIncrement (sample)
open Continuum.SlabScale (slabValue)
open Continuum.GraphWeights (Partition)
open Continuum.GraphWindow (Patch)
open Continuum.ProjectedArea (half)
open Continuum.UniversalExcess (scalar)
open Continuum.RoundWindow (reference atlas)
open Continuum.SlabLimit (Law sectionBox)
namespace Continuum.SlabCalibration

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X Y Z Γ W : Window E} {n : ℕ} {α η K R M r s t a L : ℝ}
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
variable {w : ι → ℝ} {i : ι} {u : Sphere E}

variable {T : Finset (Patch Γ.region)} (a : Partition T) {F : ℝ → ℝ} {c : ℝ}

theorem directional (p : 0 < α) (h : Smooth Γ.region) (d : Module.finrank ℝ E = n+1)
    {φ : Sphere E → ℝ} (f : PlanarDensity.Represents α Γ n φ) (u : Sphere E) :
    φ u = scalar E α n * Directions.width (half a) (u:E) := by
  have _ : Nontrivial E := Module.finrank_pos_iff.mp (by rw [d];omega)
  have m := RoundWindow.smooth (E := E)
  obtain ⟨ψ,g⟩ := PlanarDensity.exists_density p (Γ := reference E) m d
  obtain ⟨v,w⟩ := RoundWindow.direction (atlas E)
  have j := AreaRigidity.calibration (atlas E) (atlas E) p m d g v w (atlas E) m m
  rw [scalar,j,mul_div_cancel_right₀ _ (RoundWindow.nonzero _)]
  exact AreaRigidity.directional (atlas E) a p m h d g v w f u

theorem dyadic (p : 0 < α) (h : Smooth Γ.region) (d : Module.finrank ℝ E = n+1)
    (u : Sphere E) :
    Tendsto (fun m : ℕ => density b α Γ n (2^m) u) atTop
      (𝓝 (scalar E α n * Directions.width (half a) (u:E))) := by
  obtain ⟨φ,g⟩ := PlanarDensity.uniform b p h d
  rw [← directional a p h d (PlanarDensity.represent b p h d g) u]
  exact ((continuous_eval_const u).tendsto φ).comp g

theorem identify (p : 0 < α) (h : Smooth Γ.region) (d : Module.finrank ℝ E = n+1)
    (w : Law b α Γ n i F) (f : Tendsto F atTop (𝓝 c)) :
    scalar E α n * Directions.width (half a) (b i) = c := by
  obtain ⟨η,K,j,l⟩ := SlabLimit.compare b p h d w
  have e : Tendsto (fun L => density b α Γ n L (axis b i) - F L) atTop (𝓝 0) := by
    apply ExcessLimit.decay (K:=K) j
    simpa only [sub_zero] using (eventually_ge_atTop (1:ℝ)).mono l
  have z := e.add f
  simp only [sub_add_cancel,zero_add] at z
  exact tendsto_nhds_unique (dyadic b a p h d (axis b i))
    (z.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))

end Continuum.SlabCalibration
