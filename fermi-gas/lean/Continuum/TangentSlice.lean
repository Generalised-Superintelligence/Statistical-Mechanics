module

public import Continuum.FlatSlice

/-!
# Symmetric difference between the curved and tangent masks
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
namespace Continuum.TangentSlice

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {W X Y : Window E} {u ν : Sphere E} {q c : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem agree (a : y ∈ base P) (p : 0 < t) (w : ‖v‖ ≤ R)
    (b : t*width P R ≤ P.r) (k : s ∈ segment P R)
    (i : (P.K:ℝ)*R^2*t < |⟪(direction P y:E),v⟫_ℝ + s / jac P (foot P.G y)|) :
    line P t y s + t • v ∈ U ↔ v ∈ below (direction P y) (s / jac P (foot P.G y)) := by
  have h := (SurfacePatch.range P (SurfacePatch.inside P a)).1
  have l := zero_lt_one.trans_le h
  rw [GraphShift.side a p w b k]
  change _ ↔ ⟪(direction P y:E),v⟫_ℝ + s / jac P (foot P.G y) < 0
  conv_rhs => rw [← mul_lt_mul_iff_right₀ l,mul_zero]
  apply PlaneMask.sign _ (i.trans_le (by
    rw [abs_mul,abs_of_pos l]
    exact le_mul_of_one_le_left (abs_nonneg _) h))
  rw [mul_add,mul_div_cancel₀ _ l.ne',add_sub_add_right_eq_sub]
  exact GraphShift.quadratic a p w b

def cost (P : Patch U) (R : ℝ) := HeightBand.cost E R * ((P.K:ℝ)*R^2)

theorem positive (P : Patch U) (R : ℝ) : 0 ≤ cost P R := by
  unfold cost HeightBand.cost
  positivity

theorem distance {P : Patch D.region} (a : y ∈ base P) (p : 0 < t)
    (w : X.region ⊆ closedBall (0:E) R)
    (b : t*width P R ≤ P.r) (k : s ∈ segment P R) :
    volume.real (symmDiff (slice D X (line P t y s) t).region
      (mask X (direction P y) (s / jac P (foot P.G y))).region) ≤ cost P R*t := by
  rw [cost,mul_assoc]
  refine PlaneMask.difference w (D.measurable.preimage
    (show Measurable (fun v => line P t y s + t • v) by fun_prop)) _ _ (by positivity) ?_
  intro v i j
  exact agree a p ((dist_zero_right _).ge.trans (mem_closedBall.mp (w i))) b k j

omit [BorelSpace E] in
theorem center {P : Patch D.region} (a : y ∈ base P) (p : 0 < t) (r : 0 < R)
    (b : t*width P R ≤ P.r) (k : s ∈ segment P R) :
    (0:E) ∈ GraphTube.pull D.region (line P t y s) t ↔ s / jac P (foot P.G y) < 0 := by
  have l := zero_lt_one.trans_le (SurfacePatch.range P (SurfacePatch.inside P a)).1
  have h := GraphShift.side a p (v := (0:E)) (by rw [norm_zero];exact r.le) b k
  change line P t y s + t • (0:E) ∈ D.region ↔ _
  rw [h,div_lt_iff₀ l,zero_mul,GraphShift.slope,smul_zero,add_zero,
    GraphWindow.level,zero_div,zero_add]

theorem compare {P : Patch D.region} (a : y ∈ base P) (p : 0 < t) (r : 0 < R)
    (b : t*width P R ≤ P.r) (k : s ∈ segment P R)
    (α : ℝ) (Γ X : Window E) (L : ℝ) :
    layer α D Γ X L t (line P t y s) -
      profile α (scale Γ L) X (direction P y) (s / jac P (foot P.G y)) =
    value α (slice D X (line P t y s) t) (scale Γ L) -
      value α (mask X (direction P y) (s / jac P (foot P.G y))) (scale Γ L) := by
  unfold layer BoxLocalization.response profile PlaneMask.energy
  have h := center a p r b k
  simp only [indicator,h,mem_Iio,sub_sub_sub_cancel_right]
  rfl

end Continuum.TangentSlice
