module

public import Lattice.CrossPolyPrisms

/-!
# Exact matching off the quadratic edge tube
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace
open Continuum.GraphWindow (Graph foot)
open Lattice.SamplingPoly
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {U : Set (E d)} (C : Cover U)

theorem near_of_plane {f : Face d} (hf : f ∈ C.F) {p : E d} (hp : p ∈ hyperplane f)
    (x : E d) : |⟪f.1,x⟫_ℝ-f.2| ≤ dist p x := by
  change ⟪f.1,p⟫_ℝ = f.2 at hp
  rw [← hp,← inner_sub_right,dist_comm,dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [C.unit _ hf,one_mul])

theorem unique_near {f g : Face d} (hf : f ∈ C.F) (hg : g ∈ C.F)
    {x : E d} {B r : ℝ} (hb : ‖x‖ ≤ B) (he : x ∉ edges C.F B r)
    (hfn : |⟪f.1,x⟫_ℝ-f.2| ≤ r) (hgn : |⟪g.1,x⟫_ℝ-g.2| ≤ r) :
    f = g := by
  by_contra ne
  have hp : (f,g) ∈ pairs C.F := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hf,hg⟩,ne⟩
  apply he
  exact mem_iUnion.mpr ⟨(f,g),mem_iUnion.mpr ⟨hp,⟨by
    rw [mem_closedBall,dist_zero_right]; exact hb,hfn,hgn⟩⟩⟩

theorem only_plane {f : Face d} (hf : f ∈ C.F) {x : E d} {B r : ℝ}
    (hb : ‖x‖ ≤ B) (he : x ∉ edges C.F B r)
    (hn : |⟪f.1,x⟫_ℝ-f.2| ≤ r) :
    ∀ w ∈ ball x r, w ∈ frontier U → w ∈ hyperplane f := by
  intro w hw hfr
  obtain ⟨g,hg,hp⟩ := C.contains w hfr
  have eq := unique_near C hf hg hb he hn
    ((near_of_plane C hg hp x).trans (mem_ball.mp hw).le)
  rwa [eq]

theorem foot_away (i : Orientation C) {x : E d} {B r : ℝ}
    (hb : ‖x‖ ≤ B) (he : x ∉ edges C.F B r)
    (hn : |(graph C i).g x| ≤ r) : foot (graph C i) x ∈ away C i := by
  rw [away_iff]
  intro f hf ne hp
  have eq := unique_near C i.1.property hf hb he
    (by rw [← graph_height_abs C i]; exact hn)
    ((near_of_plane C hf hp x).trans (by rw [Continuum.GraphWindow.dist_foot]; exact hn))
  exact ne eq.symm

theorem displacement_bound {x v : E d} {t R : ℝ} (ht : 0 ≤ t) (hv : ‖v‖ ≤ R) :
    dist (x+t • v) x ≤ t*R := by
  rw [dist_self_add_left,norm_smul_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hv ht

theorem exit_opposite (V : Finset (E d)) {t R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) {x : E d} {inside : Bool}
    (hx : x ∈ MultiLoss.exit (cut U inside) (V.image (fun v => t • v))) :
    ∃ a ∈ closedBall x (t*R), ∃ b ∈ closedBall x (t*R), a ∈ U ∧ b ∉ U := by
  obtain ⟨h,v,hv,hout⟩ := (mem_scaled V t x).mp hx
  have h₁ := mem_closedBall_self (mul_nonneg ht hR) (x:=x)
  have h₂ := mem_closedBall.mpr (displacement_bound ht (hV v hv) (x:=x))
  cases inside
  · exact ⟨x+t • v,h₂,x,h₁,by simpa [cut] using hout,h⟩
  · exact ⟨x,h₁,x+t • v,h₂,h,hout⟩

theorem exit_near (V : Finset (E d)) {t R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) {x : E d} {inside : Bool}
    (hx : x ∈ MultiLoss.exit (cut U inside) (V.image (fun v => t • v))) :
    ∃ f ∈ C.F, |⟪f.1,x⟫_ℝ-f.2| ≤ t*R := by
  obtain ⟨a,ha,b,hb,ia,ob⟩ := exit_opposite V ht hR hV hx
  rcases Continuum.PatchFlatness.boundary x (t*R) U with hall|hall|⟨p,hp,hfront⟩
  · exact (ob (hall hb)).elim
  · exact (hall ha ia).elim
  obtain ⟨f,hf,hplane⟩ := C.contains p hfront
  exact ⟨f,hf,(near_of_plane C hf hplane x).trans (mem_closedBall.mp hp)⟩

theorem exit_to_slab (op : IsOpen U) (regular : interior (closure U) = U)
    (V : Finset (E d)) {t R B : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) {x : E d} (hb : ‖x‖ ≤ B)
    (he : x ∉ edges C.F B (2*(t*R))) {inside : Bool}
    (hx : x ∈ MultiLoss.exit (cut U inside) (V.image (fun v => t • v))) :
    ∃ i : Orientation C, x ∈ slab C i V t inside := by
  have hr : 0 < t*R := mul_pos ht hR
  obtain ⟨f,hf,hnear⟩ := exit_near C V ht.le hR.le hV hx
  have hn : |⟪f.1,x⟫_ℝ-f.2| ≤ 2*(t*R) := by linarith
  have only := only_plane C hf hb he hn
  obtain ⟨a,ha,b,hb',ia,ob⟩ := exit_opposite V ht.le hR.le hV hx
  have a' : a ∈ ball x (2*(t*R)) := mem_ball.mpr ((mem_closedBall.mp ha).trans_lt (by linarith))
  have b' : b ∈ ball x (2*(t*R)) := mem_ball.mpr ((mem_closedBall.mp hb').trans_lt (by linarith))
  obtain ⟨i,hi,shape⟩ := nonconstant_shape C op regular hf a' b' ia ob only
  have hnear' : |(graph C i).g x| ≤ t*R := by rw [graph_height_abs,hi]; exact hnear
  have hp : foot (graph C i) x ∈ ball x (2*(t*R)) := by
    rw [mem_ball,Continuum.GraphWindow.dist_foot]
    exact hnear'.trans_lt (by linarith)
  have face_mem : foot (graph C i) x ∈ face C i :=
    ⟨Continuum.GraphWindow.level _ _,foot_away C i hb he (hnear'.trans (by linarith)),
      agrees_local C i shape hp⟩
  have hv (v : E d) (hv : v ∈ V) : x+t • v ∈ ball x (2*(t*R)) :=
    mem_ball.mpr ((displacement_bound ht.le (hV v hv) (x:=x)).trans_lt (by linarith))
  exact ⟨i,face_mem,(local_exit_iff C i (by linarith) ht V hv shape inside).mp hx⟩

theorem slab_shape (op : IsOpen U) (regular : interior (closure U) = U)
    (V : Finset (E d)) {t R B : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) {x : E d} (hb : ‖x‖ ≤ B)
    (he : x ∉ edges C.F B (2*(t*R))) {inside : Bool}
    {i : Orientation C} (hx : x ∈ slab C i V t inside) :
    agrees C i x (2*(t*R)) := by
  have hr := mul_pos ht hR
  have hnear : |(graph C i).g x| ≤ t*R := heights_bound C i V ht.le hR.le hV hx.2
  have hn : |⟪i.1.val.1,x⟫_ℝ-i.1.val.2| ≤ 2*(t*R) := by
    rw [← graph_height_abs C i]
    exact hnear.trans (by linarith)
  have only := only_plane C i.1.property hb he hn
  have hp : foot (graph C i) x ∈ ball x (2*(t*R)) := by
    rw [mem_ball,Continuum.GraphWindow.dist_foot]
    exact hnear.trans_lt (by linarith)
  exact shape_from_face C op regular i hx.1 hp only

theorem slab_to_exit (op : IsOpen U) (regular : interior (closure U) = U)
    (V : Finset (E d)) {t R B : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) {x : E d} (hb : ‖x‖ ≤ B)
    (he : x ∉ edges C.F B (2*(t*R))) {inside : Bool}
    {i : Orientation C} (hx : x ∈ slab C i V t inside) :
    x ∈ MultiLoss.exit (cut U inside) (V.image (fun v => t • v)) := by
  have hr := mul_pos ht hR
  have hv (v : E d) (hv : v ∈ V) : x+t • v ∈ ball x (2*(t*R)) :=
    mem_ball.mpr ((displacement_bound ht.le (hV v hv) (x:=x)).trans_lt (by linarith))
  exact (local_exit_iff C i (by linarith) ht V hv
    (slab_shape C op regular V ht hR hV hb he hx) inside).mpr hx.2

theorem opposite_height {i j : Orientation C} (he : i.1.val = j.1.val) (hne : i ≠ j)
    (w : E d) : (graph C j).g w = -(graph C i).g w := by
  have ef : i.1 = j.1 := Subtype.ext he
  have es : sign C j = -sign C i := by
    rcases i with ⟨f,p⟩
    rcases j with ⟨g,q⟩
    change f = g at ef
    subst g
    cases p <;> cases q
    · exact (hne rfl).elim
    · norm_num [sign]
    · norm_num [sign]
    · exact (hne rfl).elim
  rw [graph_height,graph_height,he,es,neg_mul]

theorem slab_unique (op : IsOpen U) (regular : interior (closure U) = U)
    (V : Finset (E d)) {t R B : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hV : ∀ v ∈ V, ‖v‖ ≤ R) {x : E d} (hb : ‖x‖ ≤ B)
    (he : x ∉ edges C.F B (2*(t*R))) {inside : Bool}
    {i j : Orientation C} (hi : x ∈ slab C i V t inside)
    (hj : x ∈ slab C j V t inside) : i = j := by
  have hr := mul_pos ht hR
  have ni : |(graph C i).g x| ≤ t*R := heights_bound C i V ht.le hR.le hV hi.2
  have nj : |(graph C j).g x| ≤ t*R := heights_bound C j V ht.le hR.le hV hj.2
  have eq := unique_near C i.1.property j.1.property hb he
    (by rw [← graph_height_abs C i]; exact ni.trans (by linarith))
    (by rw [← graph_height_abs C j]; exact nj.trans (by linarith))
  by_contra hne
  have hi' := slab_shape C op regular V ht hR hV hb he hi
  have hj' := slab_shape C op regular V ht hR hV hb he hj
  let p := foot (graph C i) x
  have hp : p ∈ ball x (2*(t*R)) := by
    rw [mem_ball,show dist p x = |(graph C i).g x| from Continuum.GraphWindow.dist_foot _ _]
    exact ni.trans_lt (by linarith)
  have hz' := Continuum.GraphWindow.level (graph C i) x
  change ⟪normal C i,p⟫_ℝ-level C i = 0 at hz'
  have hz : ⟪normal C i,p⟫_ℝ = level C i := sub_eq_zero.mp hz'
  obtain ⟨⟨y,hy,_,hl⟩,_⟩ := near_sides (normal_unit C i) hp hz (by norm_num : (0:ℝ) < 1)
  have yi : (graph C i).g y < 0 := sub_lt_zero.mpr hl
  have yj := (hj' y hy).mp ((hi' y hy).mpr yi)
  rw [opposite_height C eq hne y] at yj
  linarith

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.exit_to_slab
#print axioms Lattice.CrossPoly.slab_to_exit
#print axioms Lattice.CrossPoly.slab_unique
