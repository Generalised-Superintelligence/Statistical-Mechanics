module

public import Continuum.BoxLocalization
public import Continuum.Directions

/-!
# A finite Lipschitz partition near the boundary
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
namespace Continuum.GraphWeights

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U : Set E} {S : Finset (Patch U)} {P Q : Patch U} {f g : E → ℝ}
variable {x y z : E} {r t s L M K : ℝ}

structure Good (P : Patch U) (f : E → ℝ) : Prop where
  range : ∀ z, f z ∈ Icc (0:ℝ) 1
  zero : ∀ z, 2*P.r ≤ dist z P.x → f z = 0
  lip : ∃ K : ℝ≥0, LipschitzWith K f

def bump (P : Patch U) (z : E) := min (max (4 - 2/P.r*dist z P.x) 0) 1

theorem plateau (h : dist z P.x ≤ P.r + P.r/2) : bump P z = 1 := by
  have p := P.pos
  refine min_eq_right (le_trans ?_ (le_max_left _ _))
  rw [div_mul_eq_mul_div]
  field_simp
  linarith

theorem good (P : Patch U) : Good P (bump P) := by
  have p := P.pos
  refine ⟨fun z => ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩,?_,?_⟩
  · intro z h
    have w : 4 - 2/P.r * dist z P.x ≤ 0 := by
      rw [div_mul_eq_mul_div]
      field_simp
      linarith
    rw [bump,max_eq_right w,min_eq_left zero_le_one]
  let k : ℝ≥0 := ⟨2/P.r,by positivity⟩
  have u : LipschitzWith k (fun z => 4-2/P.r*dist z P.x) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro z y
    rw [Real.dist_eq,sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2/P.r)]
    exact mul_le_mul_of_nonneg_left ((abs_dist_sub_le y z P.x).trans_eq (dist_comm _ _))
      (by positivity)
  exact ⟨k,(u.max_const 0).min_const 1⟩

theorem cont (h : Good P f) : Continuous f := by
  obtain ⟨_,w⟩ := h.lip
  exact w.continuous

theorem fade (h : Good P f) (a : Good Q g) : Good P (fun z => f z * (1-g z)) := by
  refine ⟨fun z => ⟨mul_nonneg (h.range z).1 (sub_nonneg.mpr (a.range z).2),
    (mul_le_of_le_one_right (h.range z).1 (sub_le_self _ (a.range z).1)).trans
      (h.range z).2⟩,fun z i => by rw [h.zero z i,zero_mul],?_⟩
  obtain ⟨K,k⟩ := h.lip
  obtain ⟨M,m⟩ := a.lip
  refine ⟨K+M,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  rw [Real.dist_eq,NNReal.coe_add,add_mul]
  have j := k.dist_le_mul x y
  have i := m.dist_le_mul y x
  rw [Real.dist_eq] at j
  rw [Real.dist_eq,dist_comm] at i
  rw [show f x * (1-g x)-f y*(1-g y) = (f x-f y)*(1-g x)+f y*(g y-g x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (a.range x).2),abs_of_nonneg (h.range y).1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (a.range x).1)).trans j)
    ((mul_le_of_le_one_left (abs_nonneg _) (h.range y).2).trans i)

theorem assemble (S : Finset (Patch U)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ w : Patch U → E → ℝ, (∀ P ∈ S, Good P (w P)) ∧
      ∀ z : E, (∃ P ∈ S, dist z P.x ≤ P.r+δ) → ∑ P ∈ S, w P z = 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,0,by simp,by simp⟩
  | @insert P S a ih =>
    obtain ⟨δ,p,w,b,k⟩ := ih
    let u (Q : Patch U) (z : E) := if Q = P then bump P z else w Q z*(1-bump P z)
    have l (Q) (h : Q ∈ S) : u Q = fun z => w Q z*(1-bump P z) := by
      have j : Q ≠ P := fun e => a (e ▸ h)
      simp [u,j]
    have v := P.pos
    refine ⟨min δ (P.r/2),by positivity,u,?_,?_⟩
    · intro Q q
      rcases Finset.mem_insert.mp q with rfl|i
      · simpa [u] using good Q
      rw [l _ i]
      exact fade (b Q i) (good P)
    intro z e
    rw [Finset.sum_insert a]
    have y : ∑ Q ∈ S, u Q z = (∑ Q ∈ S, w Q z)*(1-bump P z) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun Q i => by rw [l Q i])
    rw [y,show u P z = bump P z by simp [u]]
    obtain ⟨Q,j,i⟩ := e
    rcases Finset.mem_insert.mp j with rfl|q
    · rw [plateau (i.trans (add_le_add_right (min_le_right _ _) _))]
      ring
    rw [k z ⟨Q,q,i.trans (add_le_add_right (min_le_left _ _) _)⟩]
    ring

structure Partition (S : Finset (Patch U)) where
  δ : ℝ
  pos : 0 < δ
  w : Patch U → E → ℝ
  valid : ∀ P ∈ S, Good P (w P)
  total : ∀ z : E, (∃ y ∈ frontier U, dist z y ≤ δ) → ∑ P ∈ S, w P z = 1

theorem exists_partition (a : Atlas U S) : Nonempty (Partition S) := by
  obtain ⟨δ,p,w,h,k⟩ := assemble S
  refine ⟨⟨δ,p,w,h,?_⟩⟩
  rintro z ⟨y,i,j⟩
  obtain ⟨P,u⟩ := mem_iUnion.mp (a i)
  obtain ⟨m,b⟩ := mem_iUnion.mp u
  exact k z ⟨P,m,by linarith [mem_ball.mp b,dist_triangle z y P.x]⟩

end Continuum.GraphWeights
