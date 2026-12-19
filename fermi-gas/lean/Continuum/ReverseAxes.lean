module

public import Continuum.TwoFaces

/-!
# Reflection of all probing axes and selection of the even part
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
namespace Continuum.ReverseAxes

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

theorem reflection (X : Window E) (x : E) :
    x ∈ (scale X (-1)).region ↔ -x ∈ X.region := by
  change x ∈ (-1:ℝ) • X.region ↔ _
  constructor
  · rintro ⟨y,h,e⟩
    rw [← e]
    simpa using h
  exact fun h => ⟨-x,h,by simp⟩

theorem cuts (X : Window E) (u : Sphere E) (s : ℝ) :
    mask (scale X (-1)) u s = scale (mask X (flip u) s) (-1) := by
  apply Rectangles.ext
  intro x
  rw [reflection]
  change x ∈ (scale X (-1)).region ∧ ⟪(u:E),x⟫_ℝ+s < 0 ↔
    -x ∈ X.region ∧ ⟪-(u:E),-x⟫_ℝ+s < 0
  rw [reflection,inner_neg_left,inner_neg_right,neg_neg]

theorem reflected (w : ι → ℝ) :
    box (b.map (LinearIsometryEquiv.neg ℝ)) w = scale (box b w) (-1) := by
  apply Rectangles.ext
  intro x
  rw [reflection]
  change x ∈ Rectangles.cell (b.map (LinearIsometryEquiv.neg ℝ)) w ↔ -x ∈ Rectangles.cell b w
  simp [Rectangles.cell,OrthonormalBasis.map_apply,inner_neg_left,inner_neg_right]

theorem integral (p : 0 < α) (Γ X : Window E) (u : Sphere E) :
    FlatSlice.integral α Γ (scale X (-1)) u = FlatSlice.integral α Γ X (flip u) := by
  simp only [FlatSlice.integral,profile,PlaneMask.energy,cuts,ReflectionTrace.even _ _ p]

theorem box_sum (p : 0 < α) (Γ : Window E) (w : ι → ℝ) (u : Sphere E) :
    total α Γ (box b w) u =
      FlatSlice.integral α Γ (box b w) u +
      FlatSlice.integral α Γ (box (b.map (LinearIsometryEquiv.neg ℝ)) w) u := by
  rw [TwoFaces.sum p,reflected,integral p]

end Continuum.ReverseAxes
