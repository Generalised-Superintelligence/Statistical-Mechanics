module

public import Lattice.SamplingPoly
public import Continuum.HeightIntegral
public import Lattice.MultiLoss

/-!
# Oriented regular faces of a finite affine boundary cover

A face is defined by its actual one-sided local geometry, rather than
by the arbitrary orientation supplied by the covering hyperplanes.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ENNReal
open Continuum.GraphWindow (Graph foot)
open Lattice.SamplingPoly
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d]

structure Cover (U : Set (E d)) where
  F : Finset (Face d)
  unit : ∀ f ∈ F, ‖f.1‖ = 1
  contains : ∀ x ∈ frontier U, ∃ f ∈ F, x ∈ hyperplane f
  distinct : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → hyperplane f ≠ hyperplane g

theorem exists_cover {U : Set (E d)} (h : FlatBoundary U) : Nonempty (Cover U) := by
  obtain ⟨F,hF,hc,hd⟩ := h.distinct_cover
  exact ⟨⟨F,hF,hc,hd⟩⟩

variable {U : Set (E d)} (C : Cover U)

abbrev Orientation := (↥C.F) × Bool

def sign (i : Orientation C) : ℝ := if i.2 then 1 else -1

theorem sign_sq (i : Orientation C) : sign C i^2 = 1 := by
  rcases i with ⟨f,b⟩; cases b <;> norm_num [sign]

theorem sign_abs (i : Orientation C) : |sign C i| = 1 := by
  rcases i with ⟨f,b⟩; cases b <;> norm_num [sign]

def normal (i : Orientation C) : E d := sign C i • i.1.val.1

def level (i : Orientation C) : ℝ := sign C i * i.1.val.2

theorem normal_unit (i : Orientation C) : ‖normal C i‖ = 1 := by
  rw [normal,norm_smul,Real.norm_eq_abs,sign_abs,C.unit _ i.1.property,mul_one]

def graph (i : Orientation C) : Graph (E d) :=
  Continuum.TubeCuts.affine (normal_unit C i) (level C i)

theorem graph_height (i : Orientation C) (x : E d) :
    (graph C i).g x = sign C i * (⟪i.1.val.1,x⟫_ℝ-i.1.val.2) := by
  change ⟪normal C i,x⟫_ℝ-level C i = _
  rw [normal,real_inner_smul_left,level,mul_sub]

theorem graph_height_abs (i : Orientation C) (x : E d) :
    |(graph C i).g x| = |⟪i.1.val.1,x⟫_ℝ-i.1.val.2| := by
  rw [graph_height,abs_mul,sign_abs,one_mul]

theorem graph_zero_iff (i : Orientation C) (x : E d) :
    (graph C i).g x = 0 ↔ x ∈ hyperplane i.1.val := by
  have h : sign C i ≠ 0 := by
    intro z
    have e := sign_abs C i
    rw [z,abs_zero] at e
    norm_num at e
  rw [graph_height,mul_eq_zero,or_iff_right h,sub_eq_zero]
  rfl

def direction (i : Orientation C) : Continuum.Directions.Sphere (E d) :=
  ⟨normal C i,by rw [Metric.mem_sphere,dist_zero_right,normal_unit]⟩

theorem foot_continuous (i : Orientation C) : Continuous (foot (graph C i)) := by
  unfold foot
  exact continuous_id.add ((graph C i).continuous.neg.smul continuous_const)

theorem foot_mem_plane (i : Orientation C) (x : E d) :
    foot (graph C i) x ∈ hyperplane i.1.val :=
  (graph_zero_iff C i _).mp (Continuum.GraphWindow.level _ _)

theorem foot_shift (i : Orientation C) (x : E d) (t : ℝ) :
    foot (graph C i) (foot (graph C i) x+t • (graph C i).e) = foot (graph C i) x := by
  rw [Continuum.GraphWindow.foot_shift]
  change foot (graph C i) x + (-(graph C i).g (foot (graph C i) x)) • (graph C i).e = _
  rw [Continuum.GraphWindow.level,neg_zero,zero_smul,add_zero]

theorem height_shift (i : Orientation C) (x : E d) (t : ℝ) :
    (graph C i).g (foot (graph C i) x+t • (graph C i).e) = t := by
  rw [(graph C i).height,Continuum.GraphWindow.level,zero_add]

def localBelow (U : Set (E d)) (G : Graph (E d)) : Set (E d) :=
  {x | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, (y ∈ U ↔ G.g y < 0)}

theorem localBelow_open (U : Set (E d)) (G : Graph (E d)) : IsOpen (localBelow U G) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨r,hr,shape⟩ := hx
  refine ⟨r,hr,fun y hy => ?_⟩
  have h : 0 < r - dist y x := sub_pos.mpr (mem_ball.mp hy)
  refine ⟨r - dist y x,h,fun z hz => shape z ?_⟩
  rw [mem_ball] at hz ⊢
  linarith [dist_triangle z y x]

def away (i : Orientation C) : Set (E d) :=
  (⋃ f ∈ C.F.filter (fun f => f ≠ i.1.val), hyperplane f)ᶜ

theorem away_iff (i : Orientation C) (x : E d) :
    x ∈ away C i ↔ ∀ f ∈ C.F, f ≠ i.1.val → x ∉ hyperplane f := by
  simp [away,Finset.mem_filter]

theorem away_measurable (i : Orientation C) : MeasurableSet (away C i) := by
  unfold away
  exact ((C.F.filter _).measurableSet_biUnion fun f _ =>
    measurableSet_eq_fun (by fun_prop) measurable_const).compl

def face (i : Orientation C) : Set (E d) :=
  {x | (graph C i).g x = 0} ∩ (away C i ∩ localBelow U (graph C i))

theorem face_measurable (i : Orientation C) : MeasurableSet (face C i) := by
  exact (measurableSet_eq_fun (graph C i).continuous.measurable measurable_const).inter
    ((away_measurable C i).inter (localBelow_open U _).measurableSet)

theorem shape_frontier (op : IsOpen U) (G : Graph (E d)) {x : E d}
    (z : G.g x = 0) (h : x ∈ localBelow U G) : x ∈ frontier U := by
  obtain ⟨r,hr,shape⟩ := h
  rw [op.frontier_eq]
  refine ⟨?_,?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε he
    let s := min r ε / 2
    have hs : 0 < s := div_pos (lt_min hr he) (by norm_num)
    have d : dist (x+(-s) • G.e) x = s := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,G.unit,mul_one,Real.norm_eq_abs,
        abs_neg,abs_of_pos hs]
    have hp : x+(-s) • G.e ∈ ball x r := by
      rw [mem_ball,d]
      dsimp [s]
      linarith [min_le_left r ε]
    refine ⟨x+(-s) • G.e,(shape _ hp).mpr ?_,?_⟩
    · rw [G.height,z,zero_add]
      exact neg_neg_of_pos hs
    · rw [dist_comm,d]
      dsimp [s]
      linarith [min_le_right r ε]
  · exact fun hx => (lt_irrefl (0:ℝ)) (z ▸ (shape x (mem_ball_self hr)).mp hx)

theorem face_frontier (op : IsOpen U) (i : Orientation C) : face C i ⊆ frontier U :=
  fun _ hx => shape_frontier op _ hx.1 hx.2.2

theorem face_bounded (op : IsOpen U) (bnd : Bornology.IsBounded U)
    (i : Orientation C) : Bornology.IsBounded (face C i) :=
  bnd.closure.subset ((face_frontier C op i).trans frontier_subset_closure)

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.face_frontier
