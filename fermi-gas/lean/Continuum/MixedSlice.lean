module

public import Continuum.AxisSlab

/-!
# Spatially localized mixed differences
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace Metric
open scoped Classical Pointwise ENNReal NNReal
open Continuum.Band (Window move)
open Continuum.GraphWindow (Smooth)
open Continuum.GraphTube (Thin tube)
open Continuum.WindowVariation (Variation)
open Continuum.MixedWindow (Cuts mixed combined)
open Continuum.UniformMixed (Gap)
open Continuum.ScaledMixed (scale)
open Continuum.TraceExcess (value)
open Continuum.Rectangles (cell box)
open Continuum.WindowSlice (slice crop cut)
open Continuum.BoxAverage (sample reduced localTerm)
open Continuum.WidthOperator (Valid applyAll)
open Continuum.WidthChange (second Curvature)
open Function (update)
namespace Continuum.MixedSlice

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {Z W : Window E} {z : E} {N M T K : ℝ} {n : ℕ}

def diff (F : Window E → ℝ) (X Y Z : Window E) :=
  (F (combined X Y Z) + F Z) - (F (Band.union X Z) + F (Band.union Y Z))

def remainder (α : ℝ) (Γ X Y Z : Window E) :=
  diff (fun Q => value α Q Γ) X Y Z

def density (α : ℝ) (D Γ X Y Z : Window E) (t : ℝ) (z : E) :=
  diff (fun Q => localTerm α D Γ Q t z) X Y Z

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem left (F : Window E → ℝ) (p : X.region = ∅) : diff F X Y Z = 0 := by
  have k (J : Window E) : Band.union X J = J := by
    apply Rectangles.ext
    intro x
    change x ∈ X.region ∪ J.region ↔ _
    rw [p,empty_union]
  rw [diff,combined,k,k,add_comm,sub_self]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem right (F : Window E → ℝ) (p : Y.region = ∅) : diff F X Y Z = 0 := by
  have k : Band.union X Y = X := by
    apply Rectangles.ext
    intro x
    change x ∈ X.region ∪ Y.region ↔ _
    rw [p,union_empty]
  have l : Band.union Y Z = Z := by
    apply Rectangles.ext
    intro x
    change x ∈ Y.region ∪ Z.region ↔ _
    rw [p,empty_union]
  rw [diff,combined,k,l,sub_self]

omit [FiniteDimensional ℝ E] in
theorem union (D X Y : Window E) (z : E) (t : ℝ) :
    slice D (Band.union X Y) z t = Band.union (slice D X z t) (slice D Y z t) :=
  Rectangles.ext (fun _ => or_and_right)

omit [FiniteDimensional ℝ E] in
theorem restrict (p : Cuts W X Y Z) :
    Cuts W (slice D X z t) (slice D Y z t) (slice D Z z t) := by
  have e : combined (slice D X z t) (slice D Y z t) (slice D Z z t) =
      slice D (combined X Y Z) z t := by rw [combined,combined,union,union]
  refine ⟨?_,p.xy.mono inter_subset_left inter_subset_left,
    p.xz.mono inter_subset_left inter_subset_left,p.yz.mono inter_subset_left inter_subset_left⟩
  rw [e]
  exact inter_subset_left.trans p.inside

omit [FiniteDimensional ℝ E] in
theorem gap (h : Gap X Y 1) : Gap (slice D X z t) (slice D Y z t) 1 :=
  fun x a y b => h x a.1 y b.1

theorem identity :
    density α D Γ X Y Z t z = remainder α (scale Γ t)
      (slice D X z t) (slice D Y z t) (slice D Z z t) -
    D.region.indicator (fun _ => remainder α (scale Γ t) X Y Z) z := by
  by_cases h : z ∈ D.region
  · simp only [density,diff,localTerm,combined,union,remainder,indicator_of_mem h]
    ring
  simp only [density,diff,localTerm,combined,union,remainder,indicator_of_notMem h]
  ring

theorem integrate (h : 0 < α) (p : 0 < t) (v : Variation D A) (Γ X Y Z : Window E) :
    Integrable (density α D Γ X Y Z t) ∧
    (∫ z, density α D Γ X Y Z t z) = diff (fun Q => reduced α D Γ Q t) X Y Z := by
  have k (Q : Window E) := BoxAverage.integrable α D Γ Q h p v
  refine ⟨((k _).add (k _)).sub ((k _).add (k _)),?_⟩
  simp only [density,diff]
  rw [integral_sub,integral_add (k _) (k _),integral_add (k _) (k _)]
  · simp_rw [BoxAverage.integral α D Γ _ h p v]
  · exact (k _).add (k _)
  · exact (k _).add (k _)

end Continuum.MixedSlice
