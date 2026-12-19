module

public import Lattice.TangentNull

/-!
# Slicing the directional width bound by a finite family of tangent conditions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical RealInnerProductSpace
open Lattice.Atoms (vec)
open Lattice.TangentWidth (gap cap excess)
open Continuum.Directions (Sphere)
namespace Lattice.LayerSlice

variable {d : Type*} [Fintype d]

abbrev Directions (d : Type*) [Fintype d] := Sphere (EuclideanSpace ℝ d)

def plane (h : d → ℤ) := {u : Directions d | ⟪(u : EuclideanSpace ℝ d),vec h⟫ = 0}

theorem measurable (h : d → ℤ) : MeasurableSet (plane h) := by
  exact measurableSet_eq_fun (Continuous.measurable (by fun_prop)) measurable_const

theorem vanish {x : ℝ} (p : x ≠ 0) (z y : ℝ) :
    ∀ᶠ n : ℕ in atTop, gap (n*x+z) y = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ((|y|+|z|)/|x|)] with n hn
  have l : |y| + |z| < |(n:ℝ)*x| := by
    rw [abs_mul,abs_of_nonneg (a := (n:ℝ)) (Nat.cast_nonneg n)]
    exact (div_lt_iff₀ (abs_pos.mpr p)).mp hn
  have t : |y| < |(n:ℝ)*x+z| := by
    have b := abs_sub ((n:ℝ)*x+z) z
    rw [add_sub_cancel_right] at b
    linarith
  unfold gap
  rcases le_total 0 ((n:ℝ)*x+z) with s|s
  · rw [abs_of_nonneg s] at t
    rw [abs_of_nonneg (by linarith [neg_le_abs y]),abs_of_nonneg (by linarith [le_abs_self y]),
      abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonpos s] at t
    rw [abs_of_nonpos (by linarith [le_abs_self y]),abs_of_nonpos (by linarith [neg_le_abs y]),
      abs_of_nonpos (by linarith)]
    ring

def response (τ : Measure (Directions d)) (w v : d → ℤ) :=
  ∫ u : Directions d, gap ⟪(u : EuclideanSpace ℝ d),vec w⟫ ⟪(u : EuclideanSpace ℝ d),vec v⟫ ∂τ

theorem slice (τ : Measure (Directions d)) [IsFiniteMeasure τ] (h w v : d → ℤ) :
    Tendsto (fun n : ℕ => response τ (n • h + w) v) atTop
      (𝓝 (response (τ.restrict (plane h)) w v)) := by
  unfold response
  rw [← integral_indicator (measurable h)]
  refine tendsto_integral_of_dominated_convergence
    (fun u : Directions d => 2*|⟪(u : EuclideanSpace ℝ d),vec v⟫|)
    (fun n => Continuous.aestronglyMeasurable ?_)
    ((Continuum.Directions.finite_width τ _).const_mul 2)
    (fun _ => Eventually.of_forall fun _ => cap _ _) ?_
  · unfold gap
    fun_prop
  filter_upwards with u
  apply tendsto_nhds_of_eventually_eq
  have b (n : ℕ) : vec (n • h + w) = (n:ℝ) • vec h + vec w := by
    rw [← TubeCounting.direction_scale]
    simp [vec,WithLp.toLp_add]
  by_cases e : u ∈ plane h
  · rw [indicator_of_mem e]
    change ⟪(u : EuclideanSpace ℝ d),vec h⟫ = 0 at e
    exact Eventually.of_forall fun n => by rw [b,inner_add_right,real_inner_smul_right,e,mul_zero,zero_add]
  rw [indicator_of_notMem e]
  change ⟪(u : EuclideanSpace ℝ d),vec h⟫ ≠ 0 at e
  filter_upwards [vanish e ⟪(u : EuclideanSpace ℝ d),vec w⟫
    ⟪(u : EuclideanSpace ℝ d),vec v⟫] with n hn
  rwa [b,inner_add_right,real_inner_smul_right]

#print axioms slice

/-- The integrated bound for every element of the subgroup remains
valid after restricting to the equator of any one of its elements. -/
theorem narrow (G : AddSubgroup (d → ℤ)) (v : d → ℤ) {c : ℝ}
    (F : Finset (d → ℤ)) (inG : ∀ i ∈ F, i ∈ G)
    (τ : Measure (Directions d)) [IsFiniteMeasure τ]
    (bound : ∀ w ∈ G, c ≤ response τ w v)
    (avoid : ∀ᵐ u ∂τ, ∃ h ∈ F, u ∉ plane h) : c ≤ 0 := by
  induction F using Finset.induction_on generalizing τ with
  | empty =>
    have z : τ = 0 := by
      have e : ∀ᵐ _ ∂τ, False := avoid.mono fun _ h => by simp at h
      simpa using e
    simpa [response,z] using bound 0 G.zero_mem
  | @insert h F _ ih =>
    have hg := inG h (Finset.mem_insert_self ..)
    refine ih (fun i hi => inG _ (Finset.mem_insert_of_mem hi)) (τ.restrict (plane h)) ?_ ?_
    · intro w hw
      exact ge_of_tendsto (slice τ h w v) (Eventually.of_forall fun n =>
        bound _ (G.add_mem (G.nsmul_mem hg n) hw))
    filter_upwards [ae_restrict_of_ae avoid,ae_restrict_mem (measurable h)] with u t e
    obtain ⟨i,hi,y⟩ := t
    exact ⟨i,(Finset.mem_insert.mp hi).resolve_left (fun w => y (w.symm ▸ e)),y⟩

#print axioms narrow

end Lattice.LayerSlice
