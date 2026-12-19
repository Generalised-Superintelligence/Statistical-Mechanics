module

public import Continuum.GraphChart

/-!
# The mixed entropy estimate for a compact one-sided smooth boundary
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric InnerProductSpace MeasureTheory
open scoped Classical NNReal InnerProductSpace ENNReal
open Continuum.GraphWindow (Graph Smooth Patch foot)
open Continuum.PatchFlatness (Quadratic)
open Continuum.Band (Window)
open Continuum.WindowVariation (Variation)
open Continuum.MixedWindow (Cuts mixed)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.VarianceResolvent (variance)
namespace Continuum.GraphAtlas

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {U : Set E}

def Atlas (U : Set E) (S : Finset (Patch U)) :=
  frontier U ⊆ ⋃ P ∈ S, ball P.x P.r

theorem atlas (z : Bornology.IsBounded U) (h : Smooth U) : ∃ S, Atlas U S := by
  have k : IsCompact (frontier U) :=
    z.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  refine k.elim_finite_subcover (fun P : Patch U => ball P.x P.r) (fun _ => isOpen_ball) ?_
  intro x i
  obtain ⟨P,rfl⟩ := GraphWindow.patch h i
  exact mem_iUnion.mpr ⟨P,mem_ball_self P.pos⟩

omit [FiniteDimensional ℝ E] in
theorem uniform {S : Finset (Patch U)} (h : Atlas U S) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ frontier U, ∃ P ∈ S,
      y ∈ ball P.x P.r ∧ (P.K:ℝ) ≤ C ∧ P.r⁻¹ ≤ C := by
  let B (P : Patch U) := (P.K:ℝ) + P.r⁻¹
  have w (P : Patch U) : 0 ≤ B P := add_nonneg P.K.coe_nonneg (inv_nonneg.mpr P.pos.le)
  refine ⟨1+∑ P ∈ S, B P,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun P _ => w P),?_⟩
  intro y i
  obtain ⟨P,l,t⟩ := mem_iUnion₂.mp (h i)
  have m := Finset.single_le_sum (s := S) (f := B) (fun Q _ => w Q) l
  unfold B at m ⊢
  exact ⟨P,l,t,by linarith [inv_pos.mpr P.pos],by linarith [P.K.coe_nonneg]⟩

theorem tangent (z : Bornology.IsBounded U) (h : Smooth U) :
    ∃ C, 0 < C ∧ Quadratic U C := by
  obtain ⟨_,i⟩ := atlas z h
  obtain ⟨C,p,w⟩ := uniform i
  refine ⟨C,p,fun y u => ?_⟩
  obtain ⟨P,_,l,b,k⟩ := w y u
  have o : y ∈ ball P.x (8*P.r) := ball_subset_ball (by linarith [P.pos]) l
  exact ⟨_,GraphTaylor.unit P o,fun _ => GraphTaylor.tangent P u l b k⟩

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Γ D : Window E} {n : ℕ}

theorem mixed_entropy {N δ α : ℝ} (h : Smooth Γ.region)
    (e : Module.finrank ℝ E = n+1) (d : Variation D N)
    (M : ℝ) (t : 0 < δ) (p : 0 < α) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ {X Y Z : Window E} {r : ℝ}, Cuts D X Y Z → Variation X M →
        Variation Y M → Variation Z M → Gap X Y δ → 1 ≤ r →
        |(r^n)⁻¹ * mixed X Y Z (scale Γ r) (Renyi.entropy α) -
          (r^n)⁻¹ * mixed X Y Z (scale Γ r) variance * (Real.pi^2/6*(1+α⁻¹))| ≤ K*r^(-η) := by
  obtain ⟨C,c,o⟩ := tangent Γ.bounded h
  exact QuadraticEstimate.mixed_entropy o c (GraphChart.charts h e) d M t p

end Continuum.GraphAtlas
