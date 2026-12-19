module

public import Continuum.MixedSlice

/-!
# Support of the reduced mixed differences at all spatial scales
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
open Continuum.BoxEstimator (estimate probe)
open Continuum.AxisSlab (outer slab first last middle)
open Continuum.MixedSlice (remainder density)
namespace Continuum.MixedSupport

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {D X Y Γ : Window E} {q r α A B t : ℝ}

variable {Z W : Window E} {z : E} {N M T K : ℝ} {n : ℕ}

variable {R S : ℝ}

theorem near (p : 0 < α) (u : 0 < t) (s : 0 < S) (a : Cuts W X Y Z)
    (b : ∀ x ∈ W.region, ‖x‖ ≤ S) (j : density α D Γ X Y Z t z ≠ 0) :
    ∃ y ∈ frontier D.region, dist z y ≤ t*S := by
  have k : ∀ (x : E), x ∈ W.region → z+t • x ∈ closedBall z (t*S) := by
    intro x i
    rw [mem_closedBall,dist_self_add_left,norm_smul,Real.norm_eq_abs,abs_of_pos u]
    exact mul_le_mul_of_nonneg_left (b x i) u.le
  have v (c : closedBall z (t*S) ⊆ D.region ∨ closedBall z (t*S) ⊆ D.regionᶜ) :
      ∀ Q : Window E, Q.region ⊆ W.region → localTerm α D Γ Q t z = 0 := by
    intro Q l
    have e := mem_closedBall_self (x := z) (show 0 ≤ t*S by positivity)
    rw [localTerm,sub_eq_zero]
    apply WindowSlice.constant _ _ p
    intro x i
    exact c.elim (fun m => iff_of_true (m (k x (l i))) (m e))
      (fun m => iff_of_false (m (k x (l i))) (m e))
  have g : ¬(closedBall z (t*S) ⊆ D.region ∨ closedBall z (t*S) ⊆ D.regionᶜ) := by
    intro c
    have f := v c
    apply j
    rw [MixedSlice.density,MixedSlice.diff,f _ a.inside,
      f Z (fun _ i => a.inside (Or.inr i)),
      f (Band.union X Z) (fun _ i => a.inside (i.imp_left Or.inl)),
      f (Band.union Y Z) (fun _ i => a.inside (i.imp_left Or.inr))]
    ring
  rcases PatchFlatness.boundary z (t*S) D.region with c|c|⟨y,i,m⟩
  · exact (g (.inl c)).elim
  · exact (g (.inr c)).elim
  exact ⟨y,m,(dist_comm z y).le.trans (mem_closedBall.mp i)⟩

theorem occupied (h : z ∉ D.region) (j : density α D Γ X Y Z t z ≠ 0) :
    (slice D X z t).region.Nonempty ∧ (slice D Y z t).region.Nonempty := by
  rw [MixedSlice.identity,indicator_of_notMem h,sub_zero,MixedSlice.remainder] at j
  exact ⟨nonempty_iff_ne_empty.mpr fun e => j (MixedSlice.left _ e),
    nonempty_iff_ne_empty.mpr fun e => j (MixedSlice.right _ e)⟩

theorem radius (u : 0 < t) (r : 0 < R) (s : 0 < S) (a : Cuts W X Y Z)
    (g : Gap X Y 1) (b : ∀ x ∈ W.region, ‖x‖ ≤ S) (l : ∀ y ∈ D.region, ‖y‖ ≤ R)
    (j : density α D Γ X Y Z t z ≠ 0) : ‖z‖ ≤ R + (2*R)*S := by
  by_cases p : z ∈ D.region
  · exact (l _ p).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨⟨x,h⟩,⟨y,k⟩⟩ := occupied p j
  rw [WindowSlice.slice_mem] at h k
  have q := l _ h.2
  have w := l _ k.2
  have d : t ≤ 2*R := calc
    t ≤ t * dist x y := le_mul_of_one_le_right u.le (g _ h.1 _ k.1)
    _ = ‖(z+t • x)-(z+t • y)‖ := by
      rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos u,dist_eq_norm]
    _ ≤ _ := (norm_sub_le _ _).trans (by rw [two_mul];exact add_le_add q w)
  have e := b x (a.inside (Or.inl (Or.inl h.1)))
  calc
    ‖z‖ = ‖(z+t • x)-t • x‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add q (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos u]
      exact mul_le_mul d e (norm_nonneg _) (by positivity)))

theorem support (p : 0 < α) (u : 0 < t) (r : 0 < R) (s : 0 < S) (a : Cuts W X Y Z)
    (g : Gap X Y 1) (b : ∀ x ∈ W.region, ‖x‖ ≤ S) (l : ∀ y ∈ D.region, ‖y‖ ≤ R) :
    Function.support (density α D Γ X Y Z t) ⊆ tube D.region (R+(2*R)*S) (t*S) :=
  fun _ j => ⟨radius u r s a g b l j,near p u s a b j⟩

end Continuum.MixedSupport
