module

public import Continuum.SurfacePatch
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The distribution of outer normals, weighted by surface area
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
namespace Continuum.GraphArea

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

def part (P : Patch U) (f : E → ℝ) : Measure (Sphere E) :=
  ((volume.restrict (base P)).withDensity (fun y => ENNReal.ofReal (weight P f y))).map (direction P)

theorem finite (h : Good P f) : IsFiniteMeasure (part P f) := by
  have k : Integrable (weight P f) (volume.restrict (base P)) :=
    (SurfacePatch.weight_cont P h).integrableOn_compact (SurfacePatch.compact P)
  have b := isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
    k.aestronglyMeasurable (ae_of_all _ (SurfacePatch.weight_pos P h))).mpr k)
  exact Measure.isFiniteMeasure_map _ _

theorem integral (h : Good P f) (v : Continuous φ) :
    ∫ u, φ u ∂part P f = ∫ y in base P, weight P f y * φ (direction P y) := by
  have m := (SurfacePatch.compact P).measurableSet
  have c := (SurfacePatch.weight_cont P h).aemeasurable (μ := volume) m
  have a := (SurfacePatch.continuous P).aemeasurable (μ := volume) m
  rw [part,integral_map (a.mono_ac (withDensity_absolutelyContinuous _ _))
    v.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ c.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only
    rw [ENNReal.toReal_ofReal (SurfacePatch.weight_pos P h y),smul_eq_mul])

theorem integrable (h : Good P f) (v : Continuous φ) : Integrable φ (part P f) := by
  have _ := finite h
  exact v.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def area (a : Partition S) := ∑ P ∈ S, part P (a.w P)

instance area_finite (a : Partition S) : IsFiniteMeasure (area a) := by
  refine ⟨?_⟩
  rw [area,sum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro P j
  have _ := finite (a.valid P j)
  exact measure_lt_top _ _

theorem formula (a : Partition S) (v : Continuous φ) :
    ∫ u, φ u ∂area a =
      ∑ P ∈ S, ∫ y in base P, weight P (a.w P) y * φ (direction P y) := by
  rw [area,integral_finsetSum_measure (fun P j => integrable (a.valid P j) v)]
  exact Finset.sum_congr rfl fun P j => integral (a.valid P j) v

end Continuum.GraphArea
