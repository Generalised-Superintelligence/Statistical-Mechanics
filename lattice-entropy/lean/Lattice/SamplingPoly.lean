module

public import Lattice.SamplingPolyExit

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace
open scoped Classical Pointwise InnerProductSpace
open Lattice.Crystal Lattice.Atoms Lattice.Rescale Lattice.ConvexSample Lattice.Sampling
open Lattice.Symbol
open Continuum.FirstVariation

namespace Lattice.SamplingPoly

variable {d : Type*} [Fintype d]

/-- Finite intersections of strict halfspaces describe the usual
open convex polyhedra. -/
def strictPoly (F : Finset (Face d)) : Set (E d) :=
  ⋂ f ∈ F, {x | ⟪f.1,x⟫_ℝ < f.2}

theorem strictPoly_flat (F : Finset (Face d)) (hF : ∀ f ∈ F, ‖f.1‖ = 1) :
    FlatBoundary (strictPoly F) :=
  FlatBoundary.biInter F _ (fun f hf => .below (hF f hf) f.2)

theorem strictPoly_convex (F : Finset (Face d)) : Convex ℝ (strictPoly F) :=
  convex_iInter fun f => convex_iInter fun _ =>
    (convex_Iio f.2).linear_preimage (innerSL ℝ f.1).toLinearMap

/-- Regularization fills artificial lower-dimensional seams of a union
while keeping the same finite collection of possible frontier planes. -/
def regularize (S : Set (E d)) : Set (E d) := interior (closure S)

theorem regularize_flat {S : Set (E d)} (h : FlatBoundary S) :
    FlatBoundary (regularize S) := by
  obtain ⟨F,hF,H⟩ := h
  exact ⟨F,hF,fun x hx => H x (frontier_closure_subset (frontier_interior_subset hx))⟩

omit [Fintype d] in
theorem regularize_regular (S : Set (E d)) :
    interior (closure (regularize S)) = regularize S := by
  apply Subset.antisymm
  · exact interior_mono (closure_minimal interior_subset isClosed_closure)
  · exact interior_maximal subset_closure isOpen_interior

/-- In particular, finite unions of convex polyhedra, with strict
regular-open boundary convention, give the flat-boundary hypotheses. -/
theorem poly_union {ι : Type*} (I : Finset ι) (F : ι → Finset (Face d))
    (hF : ∀ i ∈ I, ∀ f ∈ F i, ‖f.1‖ = 1) :
    FlatBoundary (regularize (⋃ i ∈ I, strictPoly (F i))) ∧
      IsOpen (regularize (⋃ i ∈ I, strictPoly (F i))) ∧
      interior (closure (regularize (⋃ i ∈ I, strictPoly (F i)))) =
        regularize (⋃ i ∈ I, strictPoly (F i)) := by
  refine ⟨regularize_flat (FlatBoundary.biUnion I _ fun i hi => strictPoly_flat _ (hF i hi)),
    isOpen_interior,regularize_regular _⟩

/-- At every sequence of lattice shifts, the area-normalized variance
of sampled regular-open polyhedral regions converges to its shift mean
when the one-particle occupation tends to a Fermi projection. -/
theorem cooling (D : Set (d → ℝ)) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (flat : FlatBoundary (region D)) (regular : interior (closure (region D)) = region D)
    {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    {e : UnitAddTorus d → ℝ} {μ : ℝ} (me : Measurable e)
    (null : volume {t | e t = μ} = 0) {T : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ T n)
    (cool : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun n => areaInv d (L n) *
      (Lattice.Surface.excess (Lattice.Cooling.occupation e μ (T n)) (sites bnd (L n) (θ n)) -
       Lattice.Surface.average (Lattice.Cooling.occupation e μ (T n)) (sites bnd (L n))))
      atTop (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := flat_bound D op bnd flat
  let V := fun h : d → ℤ => variation volume (region D) (vec h)
  have nonnegative (n : ℕ) : 0 ≤ areaInv d (L n) := by
    unfold areaInv
    exact div_nonneg (zero_le_one.trans (size n)) (pow_nonneg (zero_le_one.trans (size n)) _)
  have ray (h : d → ℤ) (m : ℕ) (hm : 0 < m) :
      Tendsto (fun n => areaInv d (L n)*volumeLoss (L n • D) (m • h))
        atTop (𝓝 ((m:ℝ)*V h)) := by
    dsimp [V]
    rw [← variation_scale D bnd flat _ (Nat.cast_pos.mpr hm),
      ← TubeCounting.direction_scale]
    exact continuum_limit D op bnd flat large (m • h)
  apply (Lattice.Cooling.criterion (fun n => L n • D)
    (fun n => (op.smul₀ (zero_lt_one.trans_le (size n)).ne').measurableSet)
    (fun n => (bnd.smul₀ (L n)).measure_lt_top)
    (fun n => sites bnd (L n)) (fun n => sampled bnd (L n))
    me null nonneg cool (fun n => areaInv d (L n)) nonnegative θ V
    (fun n h => hK _ (size n) _ (ht n) h) ray).mpr
  intro h _
  exact exit_limit D op bnd flat regular large ht h

#print axioms poly_union
#print axioms cooling

end Lattice.SamplingPoly
