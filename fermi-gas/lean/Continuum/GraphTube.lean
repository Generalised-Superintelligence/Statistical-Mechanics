module

public import Continuum.HeightBand

/-!
# Uniform local boundary layers after arbitrary translations and dilations
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Continuum.HeightBand (layer)
open Continuum.GraphAtlas (Atlas)
namespace Continuum.GraphTube

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {U : Set E} {R t : ℝ}

def pull (U : Set E) (b : E) (k : ℝ) := (fun x => b+k • x) ⁻¹' U

def tube (U : Set E) (R t : ℝ) := {x : E | ‖x‖ ≤ R ∧ ∃ y ∈ frontier U, dist x y ≤ t}

def Thin (U : Set E) (R K : ℝ) :=
  0 ≤ K ∧ ∀ t : ℝ, 0 < t → volume.real (tube U R t) ≤ K*t

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact (U : Set E) (R t : ℝ) : IsCompact (tube U R t) := by
  let V := closedBall (0:E) R ×ˢ (closedBall (0:E) (R+t) ∩ frontier U)
  have k : IsCompact V := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right isClosed_frontier)
  have e : tube U R t = Prod.fst '' (V ∩ {p : E × E | dist p.1 p.2 ≤ t}) := by
    ext x
    constructor
    · rintro ⟨a,y,b,c⟩
      have w : dist y 0 ≤ R+t := by linarith [dist_triangle_left y 0 x,dist_zero_right x]
      exact ⟨(x,y),⟨⟨mem_closedBall.mpr ((dist_zero_right _).le.trans a),mem_closedBall.mpr w,b⟩,c⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨⟨a,_,b⟩,c⟩,rfl⟩
    exact ⟨(dist_zero_right _).ge.trans (mem_closedBall.mp a),y,b,c⟩
  rw [e]
  exact (k.inter_right (isClosed_le (by fun_prop) continuous_const)).image continuous_fst

def magnify (G : Graph E) (b : E) {k : ℝ} (p : 0 < k) : Graph E where
  e := G.e
  unit := G.unit
  g x := (G.g (b+k • x))/k
  continuous := by have := G.continuous; fun_prop
  height x s := by
    rw [smul_add,← add_assoc,smul_smul,G.height,add_div,mul_div_cancel_left₀ _ p.ne']

def plane (G : Graph E) (c : E) : Graph E where
  e := G.e
  unit := G.unit
  g x := ⟪G.e,x-c⟫_ℝ
  continuous := by fun_prop
  height x s := by
    rw [add_sub_right_comm,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      G.unit,one_pow,mul_one]

variable (P : Patch U) (b : E) {k : ℝ} (p : 0 < k)

def model (P : Patch U) (b : E) {k : ℝ} (p : 0 < k) (t : ℝ) :=
  if k*t ≤ P.r then magnify P.G b p else plane P.G (k⁻¹ • (P.x-b))

include p in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem estimate (w : 0 < t) {x y : E} (h : b+k • y ∈ frontier U)
    (i : b+k • y ∈ ball P.x P.r) (d : dist x y ≤ t) :
    |(model P b p t).g x| ≤ ((P.K:ℝ)+2)*t := by
  have z : dist (b+k • x) (b+k • y) ≤ k*t := by
    rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg p.le]
    exact mul_le_mul_of_nonneg_left d p.le
  have a : dist (b+k • y) P.x < P.r := mem_ball.mp i
  have v := P.pos
  unfold model
  split_ifs with g
  · have r : b+k • x ∈ ball P.x (8*P.r) := mem_ball.mpr
      (by linarith [dist_triangle (b+k • x) (b+k • y) P.x])
    have o : b+k • y ∈ ball P.x (8*P.r) := mem_ball.mpr (by linarith)
    have m := (P.lip.dist_le_mul _ r _ o).trans (mul_le_mul_of_nonneg_left z P.K.coe_nonneg)
    rw [GraphTaylor.vanish P o h,dist_zero_right,Real.norm_eq_abs] at m
    change |P.G.g (b+k • x)/k| ≤ _
    rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    nlinarith
  have o : k * ‖x - k⁻¹ • (P.x-b)‖ ≤ k * (2*t) := by
    rw [← norm_smul_of_nonneg p.le,smul_sub,smul_inv_smul₀ p.ne',
      show k • x - (P.x-b) = b+k • x - P.x by abel,← dist_eq_norm]
    linarith [dist_triangle (b+k • x) (b+k • y) P.x]
  refine (abs_real_inner_le_norm P.G.e _).trans ?_
  rw [P.G.unit,one_mul]
  exact ((mul_le_mul_iff_right₀ p).mp o).trans (by nlinarith [P.K.coe_nonneg])

theorem finite (U : Set E) (R t : ℝ) : volume (tube U R t) ≠ ∞ :=
  (compact U R t).measure_lt_top.ne

theorem uniform (z : Bornology.IsBounded U) (h : Smooth U) (R : ℝ) :
    ∃ K : ℝ, ∀ (b : E) {k : ℝ}, 0 < k → Thin (pull U b k) R K := by
  obtain ⟨S,m⟩ := GraphAtlas.atlas z h
  have w : 0 ≤ HeightBand.cost E R := by unfold HeightBand.cost; positivity
  refine ⟨∑ P ∈ S, HeightBand.cost E R * ((P.K:ℝ)+2),fun b {k} p =>
    ⟨Finset.sum_nonneg (fun _ _ => by positivity),fun t q => ?_⟩⟩
  let V (P : Patch U) := layer (model P b p t) R (((P.K:ℝ)+2)*t)
  have a : tube (pull U b k) R t ⊆ ⋃ P ∈ S, V P := by
    rintro x ⟨u,y,i,d⟩
    have v : b+k • y ∈ frontier U :=
      (show Continuous (fun x : E => b+k • x) by fun_prop).frontier_preimage_subset U i
    obtain ⟨P,j,g⟩ := mem_iUnion₂.mp (m v)
    exact mem_iUnion₂.mpr ⟨P,j,mem_closedBall.mpr ((dist_zero_right _).le.trans u),
      estimate P b p q v g d⟩
  have c : (⋃ P ∈ S, V P) ⊆ closedBall (0:E) R := iUnion₂_subset fun _ _ => inter_subset_left
  refine (measureReal_mono a (measure_ne_top_of_subset c measure_closedBall_lt_top.ne)).trans
    ((measureReal_biUnion_finset_le S V).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [mul_assoc]
  exact HeightBand.bound (model P b p t) (by positivity) _

theorem thin (z : Bornology.IsBounded U) (h : Smooth U) (R : ℝ) :
    ∃ K, Thin U R K := by
  obtain ⟨K,w⟩ := uniform z h R
  refine ⟨K,?_⟩
  have e : pull U 0 1 = U := by ext x; simp [pull]
  exact e ▸ w 0 (k := 1) zero_lt_one

end Continuum.GraphTube
