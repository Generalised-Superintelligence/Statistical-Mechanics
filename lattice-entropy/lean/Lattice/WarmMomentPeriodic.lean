module

public import Lattice.WarmMomentDifference

/-!
# Bounded derivatives of smooth periodic functions

Every derivative takes the same values at lattice-equivalent points.
The fundamental cell therefore supplies a global derivative bound.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology UnitAddTorus
open scoped Classical ContDiff Lattice.Symbol
namespace Lattice.WarmMoment

variable {d : Type*} [Fintype d]

abbrev E (d : Type*) := EuclideanSpace ℝ d

def torus (x : E d) : UnitAddTorus d := Angular.wrap x.ofLp

omit [Fintype d] in
theorem torus_add (x y : E d) : torus (x+y) = torus x+torus y := rfl

omit [Fintype d] in
theorem torus_sub (x y : E d) : torus (x-y) = torus x-torus y := rfl

def box : Set (E d) :=
  WithLp.toLp 2 '' Set.pi Set.univ (fun _ : d => Icc (0:ℝ) 1)

omit [Fintype d] in
theorem box_compact : IsCompact (box : Set (E d)) :=
  (isCompact_univ_pi fun _ : d => isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : d => ℝ))

omit [Fintype d] in
theorem representative (t : UnitAddTorus d) :
    ∃ x : E d, x ∈ box ∧ torus x = t := by
  refine ⟨WithLp.toLp 2 (Wrapped.lift 0 t), ⟨_, ?_,rfl⟩,?_⟩
  · intro i _
    have h : Wrapped.lift 0 t i ∈ Ioc ((0 : d → ℝ) i) ((0 : d → ℝ) i+1) :=
      (measurableEquivPiIoc (0 : d → ℝ) t).2 i
    exact ⟨by simpa using h.1.le, by simpa using h.2⟩
  · exact (measurableEquivPiIoc (0 : d → ℝ)).symm_apply_apply t

theorem lifted_smooth {a : UnitAddTorus d → ℝ}
    (h : ContDiff ℝ ∞ (a ∘ Angular.wrap)) :
    ContDiff ℝ ∞ (a ∘ torus) :=
  h.comp (WithLp.linearEquiv 2 ℝ (d → ℝ)).toContinuousLinearEquiv.contDiff

theorem derivative_bound {a : UnitAddTorus d → ℝ}
    (h : ContDiff ℝ ∞ (a ∘ Angular.wrap)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E d, ‖iteratedFDeriv ℝ n (a ∘ torus) x‖ ≤ C := by
  let f := a ∘ torus
  have hs : ContDiff ℝ ∞ f := lifted_smooth h
  have hc : Continuous (iteratedFDeriv ℝ n f) := hs.continuous_iteratedFDeriv (by simp)
  obtain ⟨C,hC⟩ := (box_compact.image hc.norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := representative (torus x)
  have z : torus (x-y) = 0 := by rw [torus_sub,he,sub_self]
  have tr : (fun u : E d => f (u+(x-y))) = f := by
    funext u
    simp only [f,Function.comp_apply,torus_add,z,add_zero]
  have eq := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) n (x-y) y
  rw [tr,show y+(x-y)=x by abel] at eq
  rw [← eq]
  exact (hC ⟨y,hy,rfl⟩).trans (le_max_left _ _)

end Lattice.WarmMoment
