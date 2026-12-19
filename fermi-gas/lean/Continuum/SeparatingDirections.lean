module

public import Continuum.DirectionalCut

/-!
# A finite collection of directions separates every pair at a prescribed distance
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
open Continuum.Band (Window Dom)
open Continuum.Multipliers (Acts)
open Continuum.BoundaryControl (Controls)
open scoped Classical
open Continuum.SwitchFunctions (Good)
namespace Continuum.SeparatingDirections

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Window E} {q : ℝ} {f g : E → ℝ}

variable (D)

omit [BorelSpace E] in
theorem direction {x y : E} (h : x ≠ y) :
    ∃ a : E, (∀ z ∈ closure D.region, |⟪a,z⟫_ℝ| ≤ 1/4) ∧ ⟪a,x⟫_ℝ ≠ ⟪a,y⟫_ℝ := by
  obtain ⟨C,g⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn
    (f := fun z => ⟪x-y,z⟫_ℝ) (by fun_prop)
  let d := 4*(1+|C|)
  have v : 0 < d := by unfold d; positivity
  refine ⟨d⁻¹ • (x-y),?_,?_⟩
  · intro z l
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr v),inv_mul_le_iff₀ v]
    have e := g z l
    rw [Real.norm_eq_abs] at e
    unfold d
    linarith [le_abs_self C]
  rw [← sub_ne_zero,← inner_sub_right,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_ne_zero (inv_ne_zero v.ne') (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))

theorem separate (p : 0 < q) (r : q < 1) {x y : E}
    (k : x ∈ closure D.region) (h : x ≠ y) :
    ∃ f : E → ℝ, Good D q f ∧ x ∈ interior {z | f z = 1} ∧ y ∈ interior {z | f z = 0} := by
  obtain ⟨a,l,v⟩ := direction D h
  let t := ⟪a,x⟫_ℝ
  let u : E → ℝ := fun z => dist ⟪a,z⟫_ℝ t
  have c : Continuous u := by unfold u; fun_prop
  have m : 0 < u y := dist_pos.mpr (Ne.symm v)
  let ρ := min (u y) (1/4) / 2
  have z : 0 < ρ := by unfold ρ; positivity
  let b : ContDiffBump t := ⟨ρ/2,ρ,by positivity,by linarith⟩
  have e : b.rOut+|t| ≤ 1/2 := by
    change ρ + |⟪a,x⟫_ℝ| ≤ 1/2
    unfold ρ
    linarith [min_le_right (u y) (1/4:ℝ),l x k]
  refine ⟨_,DirectionalCut.good p r b a e (fun x h => l x (subset_closure h)),?_,?_⟩
  · have o : IsOpen {w | u w < b.rIn} := isOpen_lt c continuous_const
    refine interior_maximal (fun w hw => b.one_of_mem_closedBall
      (Metric.mem_closedBall.mpr (le_of_lt hw))) o ?_
    change dist t t < b.rIn
    rw [dist_self]
    exact b.rIn_pos
  have o : IsOpen {w | b.rOut < u w} := isOpen_lt continuous_const c
  refine interior_maximal (fun w hw => b.zero_of_le_dist (le_of_lt hw)) o ?_
  change ρ < u y
  unfold ρ
  linarith [min_le_left (u y) (1/4:ℝ)]

theorem cover (p : 0 < q) (r : q < 1) {δ : ℝ} (d : 0 < δ) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, Good D q f) ∧
      ∀ x ∈ D.region, ∀ y ∈ D.region, δ ≤ dist x y → ∃ f ∈ s, f x = 1 ∧ f y = 0 := by
  let K := (closure D.region ×ˢ closure D.region) ∩ {z : E × E | δ ≤ dist z.1 z.2}
  have a := D.bounded.isCompact_closure
  have b : IsCompact K := (a.prod a).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  let U (f : E → ℝ) := interior {z | f z = 1} ×ˢ interior {z | f z = 0}
  have l : K ⊆ ⋃ f ∈ {f | Good D q f}, U f := by
    rintro ⟨x,y⟩ ⟨⟨h,_⟩,v⟩
    obtain ⟨f,g,t,u⟩ := separate D p r h (dist_pos.mp (d.trans_le v))
    exact mem_iUnion₂.mpr ⟨f,g,t,u⟩
  obtain ⟨s,k,e,j⟩ := b.elim_finite_subcover_image
    (fun _ _ => isOpen_interior.prod isOpen_interior) l
  refine ⟨e.toFinset,fun f h => k (e.mem_toFinset.mp h),?_⟩
  intro x u y v w
  obtain ⟨f,g,h,t⟩ := mem_iUnion₂.mp (j (show (x,y) ∈ K from
    ⟨⟨subset_closure u,subset_closure v⟩,w⟩))
  exact ⟨f,e.mem_toFinset.mpr g,interior_subset h,interior_subset t⟩

end Continuum.SeparatingDirections
