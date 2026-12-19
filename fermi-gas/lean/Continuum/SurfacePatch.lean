module

public import Continuum.GraphWeights

/-!
# Surface area and unit normals in one graph chart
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
namespace Continuum.SurfacePatch

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

variable (P : Patch U)

def base := strip P.G ∩ (foot P.G ⁻¹' closedBall P.x (3*P.r))

theorem projection (G : Graph E) : Continuous (foot G) :=
  continuous_id.add (G.continuous.neg.smul continuous_const)

theorem inside (h : y ∈ base P) : foot P.G y ∈ ball P.x (8*P.r) :=
  closedBall_subset_ball (by linarith [P.pos]) h.2

variable [FiniteDimensional ℝ E]

theorem compact : IsCompact (base P) := by
  have c : IsClosed (base P) := (isClosed_Icc.preimage P.G.continuous).inter
    (isClosed_closedBall.preimage (projection P.G))
  refine (isCompact_closedBall P.x (1+3*P.r)).of_isClosed_subset c ?_
  intro y i
  have a : P.G.g y ∈ Icc (0:ℝ) 1 := i.1
  have t : dist y (foot P.G y) ≤ 1 := by
    rw [dist_comm,GraphWindow.dist_foot,abs_of_nonneg a.1]
    exact a.2
  exact mem_closedBall.mpr ((dist_triangle _ _ _).trans (add_le_add t (mem_closedBall.mp i.2)))

def jac (x : E) := ‖gradient P.G.g x‖

theorem range (h : x ∈ ball P.x (8*P.r)) : jac P x ∈ Icc 1 (P.K:ℝ) := by
  refine ⟨GraphWindow.normal_size _ (P.diff _ h),?_⟩
  rw [jac,gradient,LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds h) P.lip

def direction (y : E) : Sphere E :=
  if h : y ∈ base P then
    ⟨normal P (foot P.G y),by simpa using GraphTaylor.unit P (inside P h)⟩
  else ⟨P.G.e,by simpa using P.G.unit⟩

theorem dir (h : y ∈ base P) : (direction P y : E) = normal P (foot P.G y) := by
  rw [direction,dite_eq_left h]

theorem grad : ContinuousOn (fun y => gradient P.G.g (foot P.G y)) (base P) :=
  (toDual ℝ E).symm.continuous.comp_continuousOn
    (P.slope.continuousOn.comp (projection P.G).continuousOn (fun _ h => inside P h))

theorem continuous : ContinuousOn (direction P) (base P) := by
  have q : ContinuousOn (fun y => normal P (foot P.G y)) (base P) :=
    ((grad P).norm.inv₀ fun _ i => (zero_lt_one.trans_le (range P (inside P i)).1).ne').smul
      (grad P)
  rw [continuousOn_iff_continuous_domRestrict] at q ⊢
  have a : Continuous (fun x : base P => (direction P x : E)) := by
    apply q.congr
    exact fun x => (dir P x.2).symm
  exact a.subtype_mk (fun x => (direction P x).2)

def weight (f : E → ℝ) (y : E) := f (foot P.G y) * jac P (foot P.G y)

theorem weight_cont (h : Good P f) : ContinuousOn (weight P f) (base P) :=
  ((GraphWeights.cont h).comp (projection P.G)).continuousOn.mul (grad P).norm

theorem weight_pos (h : Good P f) (y : E) : 0 ≤ weight P f y :=
  mul_nonneg (h.range _).1 (norm_nonneg _)

end Continuum.SurfacePatch
