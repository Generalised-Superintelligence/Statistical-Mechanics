module

public import Continuum.FaceScale

/-!
# Commuting the alternating width operator with finite measures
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
open Continuum.WindowSlice (cut slice)
open Continuum.WindowVariation (Variation)
open Continuum.BoxLocalization (layer model)
open Continuum.Band (finite)
open Continuum.Rectangles (box)
open Continuum.PlaneMask (mask below)
open Continuum.FlatSlice (profile)
open Continuum.WidthOperator (applyAll Valid slope delta)
open Continuum.TangentBound (rate)
open Continuum.Band (move)
open Continuum.TwoFaces (flip pair total)
open Continuum.MixedWindow (Cuts combined)
open Continuum.UniformMixed (Gap)
open Continuum.MixedSlice (diff remainder)
open Continuum.MixedBound (Control)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.WidthChange (Curvature second)
open Continuum.FaceDifference (probe)
open Continuum.FaceScale (density)
open Continuum.ProjectedArea (half)
open Continuum.SurfaceModel (flat)
namespace Continuum.WidthIntegral

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {W X Y : Window E} {u ν : Sphere E} {q c : ℝ}

variable {Z : Window E} {η : ℝ}
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

variable {B : Sphere E → (ι → ℝ) → ℝ}
variable (μ : Measure (Sphere E)) [IsFiniteMeasure μ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [MeasurableSpace E] [BorelSpace E] in
theorem step (h : ∀ w, Continuous (fun u => B u w)) (i : ι) :
    ∀ w, Continuous (fun u => slope i 1 (B u) w) := by
  intro w
  unfold WidthOperator.slope
  exact ((h _).sub (h _)).div_const _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [MeasurableSpace E] [BorelSpace E] in
theorem regular (l : List ι) (h : ∀ w, Continuous (fun u => B u w)) (x : ι → ℝ) :
    Continuous (fun u => delta l 1 (B u) x) := by
  induction l generalizing B with
  | nil => exact h _
  | cons i _ ih => exact ih (step h i)

theorem integrable (h : Continuous φ) : Integrable φ μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Fintype ι] in
theorem commute (l : List ι) (h : ∀ w, Continuous (fun u => B u w)) (x : ι → ℝ) :
    (∫ u, delta l 1 (B u) x ∂μ) = delta l 1 (fun w => ∫ u, B u w ∂μ) x := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih =>
    have e : (fun w => ∫ u, slope i 1 (B u) w ∂μ) =
        slope i 1 (fun w => ∫ u, B u w ∂μ) := by
      ext w
      unfold WidthOperator.slope
      simp only [div_one]
      exact integral_sub (integrable μ (h _)) (integrable μ (h _))
    simp_rw [delta]
    rw [ih (step h i),e]

omit [Fintype ι] in
theorem add (l : List ι) (F G : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    delta l 1 (fun w => F w + G w) x = delta l 1 F x + delta l 1 G x := by
  have e : (fun w => F w + G w) = F - (fun w => -1 * G w) := by ext; simp
  rw [e,WidthOperator.sub,WidthOperator.factor]
  ring

theorem continuity (p : 0 < α) (Γ : Window E) (n : ℕ) (r : ℝ) :
    Continuous (density b α Γ n r) :=
  (regular (B := probe b α (scale Γ r)) Finset.univ.toList
    (fun _ => TwoFaces.continuous p _ _) 0).div_const _

theorem even (p : 0 < α) (Γ : Window E) (n : ℕ) (r : ℝ) (u : Sphere E) :
    density b α Γ n r (flip u) = density b α Γ n r u := by
  have a : probe b α (scale Γ r) (flip u) = probe b α (scale Γ r) u :=
    funext (fun _ => TwoFaces.even p _ _ _)
  rw [density,a,density]

theorem formula {S : Finset (Patch D.region)} (a : Partition S) (p : 0 < α)
    (Γ : Window E) (n : ℕ) (r : ℝ) :
    (∫ u, density b α Γ n r u ∂half a) =
    (flat b a α Γ n r + flat (b.map (LinearIsometryEquiv.neg ℝ)) a α Γ n r)/2 := by
  have j (w : ι → ℝ) : (∫ u, probe b α (scale Γ r) u w ∂area a) =
      (∫ u, FlatSlice.integral α (scale Γ r) (box b w) u ∂area a) +
      ∫ u, FlatSlice.integral α (scale Γ r) (box (b.map (LinearIsometryEquiv.neg ℝ)) w) u
        ∂area a := by
    simp_rw [probe,ReverseAxes.box_sum b p]
    exact integral_add (integrable _ (FlatSlice.continuous _ _ _ p))
      (integrable _ (FlatSlice.continuous _ _ _ p))
  unfold density applyAll
  rw [half,integral_smul_measure,smul_eq_mul,integral_div,
    commute (area a) _ (B := probe b α (scale Γ r)) (fun _ => TwoFaces.continuous p _ _) _]
  simp_rw [j]
  rw [add,flat,flat,applyAll,applyAll]
  norm_num
  ring

end Continuum.WidthIntegral
