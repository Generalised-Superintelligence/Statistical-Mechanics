module

public import Lattice.RootWeights

/-!
# Continuous insertion costs on rooted binary configurations
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal NNReal
open Lattice.OrderCost Lattice.SiteChange Lattice.LocalRule
open Lattice.RootOrder Lattice.RootSlices
namespace Lattice.RootBits

abbrev Pattern (d : Type*) := (d → ℤ) → Bool

abbrev State (X d : Type*) := X × Pattern d × Pattern d × Pattern d

variable {d X : Type*}

def encode (S : Set (d → ℤ)) : Pattern d := fun i => decide (i ∈ S)

def bits (A : Pattern d) : Set (d → ℤ) := {h | A h = true}

@[simp] theorem decode (S : Set (d → ℤ)) : bits (encode S) = S := by
  ext h
  simp [bits,encode]

@[simp] theorem bit (A : Pattern d) (h : d → ℤ) : h ∈ bits A ↔ A h = true := Iff.rfl

theorem encode_cont [TopologicalSpace X] {S : X → Set (d → ℤ)}
    (h : ∀ x i, ∀ᶠ y in 𝓝 x, i ∈ S y ↔ i ∈ S x) :
    Continuous (fun x => encode (S x)) := by
  refine continuous_pi_iff.mpr fun i => continuous_iff_continuousAt.mpr fun x =>
    tendsto_nhds_of_eventually_eq ?_
  filter_upwards [h x i] with y hy
  simp [encode,hy]

theorem encode_meas [MeasurableSpace X] {S : X → Set (d → ℤ)}
    (h : ∀ i, MeasurableSet {x | i ∈ S x}) : Measurable (fun x => encode (S x)) := by
  refine measurable_pi_iff.mpr fun i => measurable_to_bool ?_
  simpa [preimage,encode] using h i

theorem read [TopologicalSpace X] {P : X → Pattern d} (c : Continuous P) (x : X)
    (i : d → ℤ) : ∀ᶠ y in 𝓝 x, P y i = P x i := by
  have a := (continuous_pi_iff.mp c i).tendsto x
  rw [nhds_discrete Bool,tendsto_pure] at a
  exact a

variable [Fintype d] [LinearOrder d] {q : Finset (d → ℤ) → ℝ} (r : Rule q)

omit [LinearOrder d] in
theorem gamma : Continuous (fun A : Pattern d => r.γ (bits A)) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨N,u⟩ := r.stable (ε/2) (half_pos he)
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ N, y i = x i :=
    (eventually_all_finset _).mpr fun i _ => read continuous_id x i
  filter_upwards [h] with y hy
  rw [Real.dist_eq]
  exact (u (bits y) (bits x) (fun i hi => by simp [hy i hi])).trans_lt (half_lt_self he)

def contribution (M A V : Pattern d) : ℝ :=
  if 0 ∈ bits A then r.γ {i | i ∈ bits A ∧ (i ∉ bits V ∨ i ∈ bits M)} else 0

theorem match_order (φ : (d → ℤ) →+ ℝ) (A V : Set (d → ℤ)) :
    contribution r (encode (lower φ)) (encode A) (encode V) = charge r φ A V V := by
  rw [contribution,charge,decode,decode,decode]
  have e : before φ A V V = {i | i ∈ A ∧ (i ∉ V ∨ i ∈ lower φ)} := by
    ext i
    simp only [before,mem_ofPred_eq]
    tauto
  rw [e]

omit [LinearOrder d] in
theorem continuous_cost [TopologicalSpace X] {M A V : X → Pattern d}
    (m : Continuous M) (a : Continuous A) (v : Continuous V) :
    Continuous (fun x => contribution r (M x) (A x) (V x)) := by
  let S (x : X) := {i | i ∈ bits (A x) ∧ (i ∉ bits (V x) ∨ i ∈ bits (M x))}
  have c : Continuous (fun x => encode (S x)) := by
    apply encode_cont
    intro x i
    filter_upwards [read a x i,read v x i,read m x i] with y ay vy my
    simp [S,ay,vy,my]
  have g : Continuous (fun x => r.γ (S x)) := by
    simpa [Function.comp_def] using (gamma r).comp c
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : A x 0 = true
  · refine (g.continuousAt.congr ?_)
    filter_upwards [read a x 0] with y hy
    simp [contribution,hy,h,S]
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [read a x 0] with y hy
    simp [contribution,hy,h]

#print axioms continuous_cost

end Lattice.RootBits
