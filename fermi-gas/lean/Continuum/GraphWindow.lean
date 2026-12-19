module

public import Continuum.QuadraticEstimate
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# One-sided boundaries in graph coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal
namespace Continuum.GraphWindow

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- In the direction e the defining function is height above a graph. -/
structure Graph (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  e : E
  unit : ‖e‖ = 1
  g : E → ℝ
  continuous : Continuous g
  height : ∀ y : E, ∀ s : ℝ, g (y + s • e) = g y + s

/-- Only the germ of the graph at a boundary point must be smooth. -/
def Smooth (U : Set E) : Prop :=
  ∀ x ∈ frontier U, ∃ G : Graph E, ContDiffAt ℝ 2 G.g x ∧
    ∀ᶠ y in 𝓝 x, (y ∈ U ↔ G.g y < 0)

structure Patch (U : Set E) where
  G : Graph E
  x : E
  center : x ∈ frontier U
  r : ℝ
  pos : 0 < r
  K : ℝ≥0
  one : 1 ≤ (K:ℝ)
  side : ∀ y ∈ ball x (8*r), y ∈ U ↔ G.g y < 0
  diff : ∀ y ∈ ball x (8*r), DifferentiableAt ℝ G.g y
  lip : LipschitzOnWith K G.g (ball x (8*r))
  slope : LipschitzOnWith K (fderiv ℝ G.g) (ball x (8*r))

variable {U : Set E} {x : E} (G : Graph E)

omit [FiniteDimensional ℝ E] in
theorem patch (h : Smooth U) (a : x ∈ frontier U) : ∃ P : Patch U, P.x = x := by
  obtain ⟨g,k,b⟩ := h x a
  obtain ⟨M,V,v,m⟩ := (k.of_le (show 1 ≤ (2:WithTop ℕ∞) by norm_num)).exists_lipschitzOnWith
  obtain ⟨N,W,w,n⟩ := (k.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g.g y :=
    (k.eventually (by norm_num)).mono fun _ i => i.differentiableAt (by norm_num)
  obtain ⟨u,j,l⟩ := Metric.mem_nhds_iff.mp ((b.and d).and (inter_mem v w))
  have t : ball x (8*(u/8)) ⊆ ball x u := by rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  refine ⟨⟨g,x,a,u/8,by positivity,1+M+N,by
    push_cast
    linarith [M.coe_nonneg,N.coe_nonneg],
    fun _ i => (l (t i)).1.1,fun _ i => (l (t i)).1.2,?_,?_⟩,rfl⟩
  · exact (m.mono (fun _ i => (l (t i)).2.1)).weaken (le_trans (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_right (by positivity)))
  exact (n.mono (fun _ i => (l (t i)).2.2)).weaken (le_add_of_nonneg_left (by positivity))

omit [FiniteDimensional ℝ E] in
theorem vertical (d : DifferentiableAt ℝ G.g x) : fderiv ℝ G.g x G.e = 1 := by
  apply (d.hasFDerivAt.hasLineDerivAt G.e).unique
  unfold HasLineDerivAt
  simp only [G.height]
  exact (hasDerivAt_id' (0:ℝ)).const_add _

theorem normal_size (d : DifferentiableAt ℝ G.g x) : 1 ≤ ‖gradient G.g x‖ := by
  have k := abs_real_inner_le_norm (gradient G.g x) G.e
  rwa [inner_gradient_left,vertical G d,abs_one,G.unit,mul_one] at k

def foot (x : E) := x + (-G.g x) • G.e

omit [FiniteDimensional ℝ E] in
theorem level (x : E) : G.g (foot G x) = 0 := by rw [foot,G.height,add_neg_cancel]

omit [FiniteDimensional ℝ E] in
theorem dist_foot (x : E) : dist (foot G x) x = |G.g x| := by
  rw [dist_eq_norm,foot,add_sub_cancel_left,norm_smul,G.unit,mul_one,norm_neg,Real.norm_eq_abs]

omit [FiniteDimensional ℝ E] in
theorem foot_shift (x : E) (t : ℝ) : foot G (x+t • G.e) = foot G x := by
  rw [foot,G.height,foot,add_assoc,← add_smul,show t + -(G.g x+t) = -G.g x by ring]

end Continuum.GraphWindow
