module

public import Continuum.ReverseAxes

/-!
# Mixed trace estimates on either side of a cutting plane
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
namespace Continuum.FaceMixed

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

omit [FiniteDimensional ℝ E] in
theorem union (X Y : Window E) (u : Sphere E) (s : ℝ) :
    mask (Band.union X Y) u s = Band.union (mask X u s) (mask Y u s) :=
  Rectangles.ext (fun _ => or_and_right)

omit [FiniteDimensional ℝ E] in
theorem cuts (h : Cuts W X Y Z) (u : Sphere E) (s : ℝ) :
    Cuts W (mask X u s) (mask Y u s) (mask Z u s) := by
  have e : combined (mask X u s) (mask Y u s) (mask Z u s) =
      mask (combined X Y Z) u s := by rw [combined,combined,union,union]
  refine ⟨?_,h.xy.mono inter_subset_left inter_subset_left,
    h.xz.mono inter_subset_left inter_subset_left,h.yz.mono inter_subset_left inter_subset_left⟩
  rw [e]
  exact inter_subset_left.trans h.inside

theorem thin (u : Sphere E) (s R : ℝ) :
    Thin (below u s) R (HeightBand.cost E R) := by
  have e : below u s = {x | ⟪(u:E),x⟫_ℝ < -s} := by
    ext x
    exact lt_neg_iff_add_neg.symm
  rw [e]
  exact TubeCuts.below (Directions.unit u) (-s) R

theorem variation (b : W.region ⊆ closedBall (0:E) R)
    (v : Thin X.region R M) (x : X.region ⊆ W.region)
    (u : Sphere E) (s : ℝ) :
    Variation X (2*(M+HeightBand.cost E R)) ∧
    Variation (mask X u s) (2*(M+HeightBand.cost E R)) := by
  have k := x.trans b
  have w := thin u s R
  exact ⟨fun y => (TubeVariation.variation v k y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right w.1) (by norm_num)) (norm_nonneg _)),
    TubeVariation.variation (TubeCuts.inter v w) (inter_subset_left.trans k)⟩

theorem identity (α : ℝ) (Γ X Y Z : Window E) (u : Sphere E) (s : ℝ) :
    diff (fun Q => pair α Γ Q u s) X Y Z =
      remainder α Γ (mask X u s) (mask Y u s) (mask Z u s) +
      remainder α Γ (mask X (flip u) (-s)) (mask Y (flip u) (-s)) (mask Z (flip u) (-s)) -
      remainder α Γ X Y Z := by
  simp only [diff,pair,remainder,combined,union]
  ring

theorem point (c : Control α W Γ (2*(M+HeightBand.cost E R)) n η K)
    (b : W.region ⊆ closedBall (0:E) R)
    (h : Cuts W X Y Z) (x : Thin X.region R M) (y : Thin Y.region R M) (e : Thin Z.region R M)
    (g : Gap X Y 1) (l : 1 ≤ r) (u : Sphere E) (s : ℝ) :
    |diff (fun Q => pair α (scale Γ r) Q u s) X Y Z| ≤ 3*(K*r^n*r^(-η)) := by
  have a := variation b x (fun _ i => h.inside (Or.inl (Or.inl i)))
  have f := variation b y (fun _ i => h.inside (Or.inl (Or.inr i)))
  have j := variation b e (fun _ i => h.inside (Or.inr i))
  have m (v : Sphere E) (t : ℝ) := c (cuts h v t)
    (a v t).2 (f v t).2 (j v t).2 (fun _ i _ k => g _ i.1 _ k.1) l
  rw [identity]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (m u s) (m (flip u) (-s)))) (c h (a u s).1 (f u s).1 (j u s).1 g l)
    |>.trans_eq ?_)
  ring

end Continuum.FaceMixed
