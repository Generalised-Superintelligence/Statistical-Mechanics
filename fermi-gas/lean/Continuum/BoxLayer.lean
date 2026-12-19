module

public import Continuum.TangentSlice

/-!
# The entropy excess as a measurable boundary layer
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
namespace Continuum.BoxLayer

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {φ ψ : Sphere E → ℝ}

variable {F : E → ℝ} {R A : ℝ}

variable {D Γ : Window E} {v : E} {α : ℝ} {n : ℕ}

variable {W X Y : Window E} {u ν : Sphere E} {q c : ℝ}

theorem measured (p : 0 < α) (u : 0 < t) (v : Variation D M) (X Γ : Window E) (r : ℝ) :
    Measurable (layer α D Γ X r t) ∧ Integrable (layer α D Γ X r t) := by
  have k : layer α D Γ X r t = BoxAverage.localTerm α D (scale Γ (r/t)) X t := by
    ext z
    simpa only [div_mul_cancel₀ r u.ne'] using BoxLocalization.layer_eq
      (α := α) D Γ X z (r/t) t
  rw [k]
  refine ⟨?_,BoxAverage.integrable α D _ X p u v⟩
  have e := funext (fun z => BoxAverage.point α D (scale Γ (r/t)) X z p u)
  change Measurable (fun z => BoxAverage.localTerm α D (scale Γ (r/t)) X t z)
  rw [e]
  exact (SliceContinuity.continuous v p X _ t).measurable.sub
    (measurable_const.indicator D.measurable)

theorem support (p : 0 < α) (u : 0 < t) (r : ℝ) (b : 0 < R)
    (m : X.region ⊆ closedBall (0:E) R) (D Γ : Window E) (z : E)
    (k : layer α D Γ X r t z ≠ 0) : ∃ x ∈ frontier D.region, dist z x ≤ t*R := by
  have l (x : E) (i : x ∈ X.region) : z+t • x ∈ closedBall z (t*R) := by
    rw [mem_closedBall,dist_self_add_left,norm_smul,Real.norm_eq_abs,abs_of_pos u]
    exact mul_le_mul_of_nonneg_left ((dist_zero_right _).ge.trans (mem_closedBall.mp (m i))) u.le
  have h (w : ∀ x ∈ X.region, z+t • x ∈ D.region ↔ z ∈ D.region) : False := by
    apply k
    have y := WindowSlice.constant w (scale Γ r) p
    unfold layer BoxLocalization.response
    change value α (slice D X z t) (scale Γ r) - _ = 0
    rw [y]
    simp [indicator,GraphTube.pull]
  have d := mem_closedBall_self (x := z) (show 0 ≤ t*R by positivity)
  rcases PatchFlatness.boundary z (t*R) D.region with i|i|⟨x,j,o⟩
  · exact (h (fun x a => iff_of_true (i (l x a)) (i d))).elim
  · exact (h (fun x a => iff_of_false (i (l x a)) (i d))).elim
  exact ⟨x,o,(dist_comm _ _).le.trans (mem_closedBall.mp j)⟩

theorem bound (p : 0 < α) (v : Variation D M)
    (b : 0 < R) (g : W.region ⊆ closedBall (0:E) R) (Γ : Window E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Window E} {r t : ℝ}, X.region ⊆ W.region → 1 ≤ r → 0 < t →
      Layer D.region R t (C*r^Module.finrank ℝ E) (layer α D Γ X r t) := by
  obtain ⟨C,c,l⟩ := TraceModulus.bounded W Γ p
  refine ⟨2*C,by positivity,?_⟩
  intro X r t e i u
  obtain ⟨m,k⟩ := measured p u v X Γ r
  refine ⟨m,k,?_,support p u r b (e.trans g) D Γ⟩
  intro z
  unfold layer BoxLocalization.response
  rw [mul_assoc,two_mul]
  refine (abs_sub _ _).trans (add_le_add (l (inter_subset_left.trans e) i) ?_)
  by_cases w : (0:E) ∈ GraphTube.pull D.region z t
  · rw [indicator_of_mem w]
    exact l e i
  rw [indicator_of_notMem w,abs_zero]
  exact (abs_nonneg _).trans (l e i)

end Continuum.BoxLayer
