module

public import Lattice.Momentum
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# A smooth cutoff in the interior of a period cell

A coordinatewise product of fixed smooth bumps is one on every sea
with the prescribed margin. Its support is compactly contained in
the open period cell. The Euclidean version is a Schwartz function.
-/

@[expose] public section
noncomputable section
open Set Topology MeasureTheory Metric
open scoped Classical BigOperators SchwartzMap ENat
namespace Lattice.ColdCutoff

variable {d : Type*} [Fintype d]

def margin (r : ℝ) : ℝ := min (r/2) (1/4)

theorem margin_pos {r : ℝ} (p : 0 < r) : 0 < margin r := by
  unfold margin
  positivity

theorem margin_le {r : ℝ} (p : 0 < r) : margin r ≤ r := by
  exact (min_le_left _ _).trans (by linarith)

theorem margin_small (r : ℝ) : margin r ≤ 1/4 := min_le_right _ _

def coordinate (b : d → ℝ) {r : ℝ} (p : 0 < r) (i : d) :
    ContDiffBump (b i+1/2) :=
  ⟨1/2-margin r,1/2-margin r/2,by linarith [margin_small r],
    by linarith [margin_pos p]⟩

def cutoff (b : d → ℝ) {r : ℝ} (p : 0 < r) (x : d → ℝ) :=
  ∏ i : d, coordinate b p i (x i)

def box (b : d → ℝ) (r : ℝ) : Set (d → ℝ) :=
  Set.pi Set.univ (fun i => Icc (b i+margin r/2) (b i+1-margin r/2))

def openCell (b : d → ℝ) : Set (d → ℝ) :=
  Set.pi Set.univ (fun i => Ioo (b i) (b i+1))

theorem cutoff_range (b : d → ℝ) {r : ℝ} (p : 0 < r) (x : d → ℝ) :
    cutoff b p x ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.prod_nonneg fun i _ => (coordinate b p i).nonneg
  · exact Finset.prod_le_one₀ (fun i _ => (coordinate b p i).nonneg)
      (fun i _ => (coordinate b p i).le_one)

theorem cutoff_one {b : d → ℝ} {r : ℝ} (p : 0 < r) {Γ : Set (d → ℝ)}
    (h : Momentum.Interior b Γ r) {x : d → ℝ} (hx : x ∈ Γ) :
    cutoff b p x = 1 := by
  unfold cutoff
  apply Finset.prod_eq_one
  intro i _
  apply (coordinate b p i).one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -(1/2-margin r) ≤ x i-(b i+1/2) ∧
    x i-(b i+1/2) ≤ 1/2-margin r
  have j := h x hx i
  constructor <;> linarith [margin_le p,j.1,j.2]

omit [Fintype d] in
theorem box_compact (b : d → ℝ) (r : ℝ) : IsCompact (box b r) :=
  isCompact_univ_pi fun _ => isCompact_Icc

omit [Fintype d] in
theorem box_inside (b : d → ℝ) {r : ℝ} (p : 0 < r) : box b r ⊆ openCell b := by
  intro x hx i _
  have h := hx i (mem_univ i)
  exact ⟨by linarith [h.1,margin_pos p],by linarith [h.2,margin_pos p]⟩

theorem support_inside (b : d → ℝ) {r : ℝ} (p : 0 < r) :
    Function.support (cutoff b p) ⊆ box b r := by
  intro x hx i _
  have ne : coordinate b p i (x i) ≠ 0 := by
    intro z
    apply hx
    unfold cutoff
    rw [Finset.prod_eq_zero (Finset.mem_univ i) z]
  have hl : dist (x i) (b i+1/2) < (coordinate b p i).rOut := by
    by_contra! a
    exact ne ((coordinate b p i).zero_of_le_dist a)
  rw [Real.dist_eq,abs_lt] at hl
  change -(1/2-margin r/2) < x i-(b i+1/2) ∧
    x i-(b i+1/2) < 1/2-margin r/2 at hl
  exact ⟨by linarith [hl.1],by linarith [hl.2]⟩

theorem tsupport_inside (b : d → ℝ) {r : ℝ} (p : 0 < r) :
    tsupport (cutoff b p) ⊆ openCell b :=
  ((closure_minimal (support_inside b p) (box_compact b r).isClosed)).trans (box_inside b p)

theorem cutoff_compact (b : d → ℝ) {r : ℝ} (p : 0 < r) :
    HasCompactSupport (cutoff b p) :=
  HasCompactSupport.of_support_subset_isCompact (box_compact b r) (support_inside b p)

theorem cutoff_smooth (b : d → ℝ) {r : ℝ} (p : 0 < r) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (cutoff b p) := by
  have h (s : Finset d) :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : d → ℝ => ∏ i ∈ s, coordinate b p i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using contDiff_const
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((coordinate b p i).contDiff.comp (contDiff_apply ℝ (fun _ : d => ℝ) i)).mul ih
  exact h Finset.univ

abbrev Eucl (d : Type*) := EuclideanSpace ℝ d

def euclidean (b : d → ℝ) {r : ℝ} (p : 0 < r) (x : Eucl d) : ℂ :=
  (cutoff b p x.ofLp : ℂ)

theorem euclidean_smooth (b : d → ℝ) {r : ℝ} (p : 0 < r) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (euclidean b p) := by
  exact Complex.ofRealCLM.contDiff.comp ((cutoff_smooth b p).comp
    ((WithLp.linearEquiv 2 ℝ (d → ℝ)).toContinuousLinearEquiv.contDiff))

theorem euclidean_compact (b : d → ℝ) {r : ℝ} (p : 0 < r) :
    HasCompactSupport (euclidean b p) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((box_compact b r).image (PiLp.continuous_toLp 2 (fun _ : d => ℝ)))
  intro x hx
  have v : cutoff b p x.ofLp ≠ 0 := by
    intro z
    exact hx (by simp [euclidean,z])
  exact ⟨x.ofLp,support_inside b p v,rfl⟩

def profile (b : d → ℝ) {r : ℝ} (p : 0 < r) : 𝓢(Eucl d,ℂ) :=
  (euclidean_compact b p).toSchwartzMap (euclidean_smooth b p)

theorem profile_apply (b : d → ℝ) {r : ℝ} (p : 0 < r) (x : Eucl d) :
    profile b p x = euclidean b p x := rfl

#print axioms cutoff_one
#print axioms cutoff_smooth
#print axioms tsupport_inside

end Lattice.ColdCutoff
