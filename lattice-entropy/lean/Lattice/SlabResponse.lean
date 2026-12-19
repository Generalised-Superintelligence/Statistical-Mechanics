module

public import Lattice.SlabLocal
public import Lattice.FlowRank

/-!
# The separated-slab estimate for all temperatures and all sample origins
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical Pointwise InnerProductSpace ContDiff
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox (Grid rect)
open Lattice.CropSecond
open Continuum.WidthOperator (Valid)
open Lattice.BoxCharge (area)
open Lattice.BoxQuiet (Same)
open Lattice.BoxScreen (Gap)
open Lattice.PropagationFaces
open Lattice.BoxBoth (Boundary)
open Lattice.Pattern (pattern)
open Lattice.SamplingPoly (FlatBoundary E)
open Continuum.GraphTube (pull tube Thin)
open Continuum.TubeCuts (affine)
open Lattice.CropTube (reach shift_bound physicalTube point_dist)
open Lattice.PropagationSmooth (cube)
open Lattice.SlabFaces (norm_cast from_area union_cost)
open Lattice.SlabThin (Uniform window)
open Lattice.BoxScale (exponent)
open Lattice.LevelChart (lift)
open Lattice.FlowCrops (Response)
open Lattice.Cooling (occupation valid)
open Lattice.FlowFamily (Bounds)
namespace Lattice.SlabResponse

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
    {e : UnitAddTorus d → ℝ} {μ α T t₀ : ℝ}

def Regular (e : UnitAddTorus d → ℝ) (μ : ℝ) :=
  ∀ x, e (Angular.wrap x) = μ → fderiv ℝ (lift e) x ≠ 0

theorem shift (he : ContDiff ℝ ∞ (lift e)) (reg : Regular e μ) :
    ContDiff ℝ ∞ (lift (fun t => e t-μ)) ∧
    ∀ x, lift (fun t => e t-μ) x = 0 → fderiv ℝ (lift (fun t => e t-μ)) x ≠ 0 := by
  refine ⟨he.sub (contDiff_const (c:=μ)),?_⟩
  intro x hx
  change fderiv ℝ (fun z => lift e z-μ) x ≠ 0
  rw [fderiv_sub_const]
  exact reg x (sub_eq_zero.mp hx)

theorem control (he : ContDiff ℝ ∞ (lift e)) (reg : Regular e μ) :
    PropagationThermal.CoolingControl e μ := by
  obtain ⟨s,f⟩ := shift he reg
  obtain ⟨a⟩ := LevelChart.exists_coordinates s f
  exact PropagationThermal.chart a.haarChart a.lower

theorem restrict_gap {X Y X' Y' : Finset (Grid d)} {r : ℕ} (h : Gap X Y r)
    (a : X' ⊆ X) (b : Y' ⊆ Y) : Gap X' Y' r :=
  ⟨fun i hi => h.left i (a hi),fun i hi => h.right i (b hi),
   fun i hi j hj => h.dist i (a hi) j (b hj)⟩

theorem response (me : Measurable e) (he : ContDiff ℝ ∞ (lift e)) (reg : Regular e μ)
    (bd : Bornology.IsBounded D) (geom : Uniform (region D)) :
    ∃ A ≥ 0, ∀ T : ℝ, 0 < T →
      Response (valid me μ T) bd (exponent (Fintype.card d)) 36 A := by
  obtain ⟨C,n,c⟩ := SlabLocal.budget bd geom
  obtain ⟨s,f⟩ := shift he reg
  have u : 0 ≤ 27*coefficient d+C := by unfold coefficient; positivity
  obtain ⟨A,hA,z⟩ := BoxBoth.uniform s f u
  refine ⟨A,hA,?_⟩
  intro T ht L hl θ hθ r hr w hw i b hb ub
  have eq (y) : occupation e μ T y = FlowLogistic.p ((e y-μ)/T) := by
    rw [occupation,ite_eq_right ht.ne']
    rfl
  have g := SlabFaces.separation hw i hb ub r
  have xy := disjoint_low_high w i hb r
  have xz := disjoint_low_middle w i b r
  have yz := (disjoint_middle_high w i b r).symm
  obtain ⟨a,t⟩ := SlabLocal.both n c hl hθ hr hw i hb ub
  refine ⟨z ht (valid me μ T) eq hr g xy xz yz a,?_⟩
  intro l
  have sub (X : Finset (Grid d)) : pattern X id (sites bd L θ) l ⊆ X :=
    Finset.filter_subset _ _
  exact z ht (valid me μ T) eq hr (restrict_gap g (sub _) (sub _)) (xy.mono (sub _) (sub _))
    (xz.mono (sub _) (sub _)) (yz.mono (sub _) (sub _)) (t l)

theorem bounds (me : Measurable e) (he : ContDiff ℝ ∞ (lift e)) (reg : Regular e μ)
    (bd : Bornology.IsBounded D) (geom : Uniform (region D)) (t₀ : ℝ) :
    Bounds me μ t₀ bd := by
  obtain ⟨A,hA,h⟩ := response me he reg bd geom
  exact FlowRank.bounds me he (control he reg) (BoxScale.positive _) (by norm_num : (0:ℝ) ≤ 36)
    hA (fun T ht => h T ht.1)

#print axioms control
#print axioms response
#print axioms bounds

end Lattice.SlabResponse
