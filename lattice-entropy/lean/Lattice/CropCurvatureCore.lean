module
public import Lattice.CropTube
public import Lattice.CropSecondGeometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical Pointwise BigOperators
open Lattice.Crystal Lattice.Rescale Lattice.ConvexSample
open Lattice.CropBox
open Lattice.CropSecond
open Lattice.Pattern
open Continuum.WidthOperator (Valid)
namespace Lattice.CropCurvature

variable {d : Type*} [Fintype d]

def rawMixed (q : Finset (Grid d) → ℝ) (w : d → ℝ) (i : d) (a : ℝ) (r : ℕ) :=
  mixed q (low w i a r) (high w i a r) (middle w i a r)

def croppedMixed (q : Finset (Grid d) → ℝ) (A : Finset (Grid d))
    (w : d → ℝ) (i : d) (a : ℝ) (r : ℕ) (m : Grid d) :=
  mixed q (pattern (low w i a r) id A m) (pattern (high w i a r) id A m)
    (pattern (middle w i a r) id A m)

def localDifference (q : Finset (Grid d) → ℝ) (A : Finset (Grid d))
    (w : d → ℝ) (i : d) (a : ℝ) (r : ℕ) (m : Grid d) :=
  croppedMixed q A w i a r m - hit A m * rawMixed q w i a r

def Controls {D : Set (d → ℝ)} (bd : Bornology.IsBounded D)
    (q : Finset (Grid d)→ℝ) (η K : ℝ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ r : ℕ, 1 ≤ r → ∀ w, Valid w →
    ∀ i : d, ∀ a : ℝ, 1 ≤ a → a ≤ 2 →
      |areaInv d (r:ℝ)*rawMixed q w i a r| ≤ K/(r:ℝ)^η ∧
      ∀ m : Grid d, |areaInv d (r:ℝ)*croppedMixed q (sites bd L θ) w i a r m| ≤ K/(r:ℝ)^η

theorem pattern_full {A U X : Finset (Grid d)} {m : Grid d}
    (sub : X ⊆ U) (h : ∀ x ∈ U, m+x ∈ A) :
    pattern X id A m = X :=
  Finset.filter_eq_self.mpr (fun x hx => h x (sub hx))

theorem mixed_empty_left (q : Finset (Grid d)→ℝ) (Y Z : Finset (Grid d)) :
    mixed q ∅ Y Z = 0 := by
  simp [mixed]
  ring

theorem mixed_empty_right (q : Finset (Grid d)→ℝ) (X Z : Finset (Grid d)) :
    mixed q X ∅ Z = 0 := by
  simp [mixed]

theorem inactive_zero (q : Finset (Grid d)→ℝ) (A : Finset (Grid d))
    (w : d→ℝ) (i : d) {a : ℝ} (ha : 1≤a) (r : ℕ) (m : Grid d)
    (hm : CropTube.Quiet A (rect r (update w i (a+2))) r m) :
    localDifference q A w i a r m = 0 := by
  rcases hm with h|h
  · have hl := pattern_full (low_subset w i a r) h.2
    have hh := pattern_full (high_subset w i a r) h.2
    have hmid := pattern_full (middle_subset w i a r) h.2
    simp [localDifference,croppedMixed,rawMixed,hl,hh,hmid,hit,h.1]
  · have hp : pattern (low w i a r) id A m = ∅ ∨
        pattern (high w i a r) id A m = ∅ := by
      by_contra hn
      push Not at hn
      obtain ⟨x,hx⟩ := hn.1
      obtain ⟨y,hy⟩ := hn.2
      obtain ⟨hx,hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,hym⟩ := Finset.mem_filter.mp hy
      exact (not_lt_of_ge (low_high_separation w i ha r hx hy))
        (h.2 x (low_subset w i a r hx) y (high_subset w i a r hy) hxm hym i)
    rcases hp with hl|hh
    · simp [localDifference,croppedMixed,hl,hit,h.1,mixed_empty_left]
    · simp [localDifference,croppedMixed,hh,hit,h.1,mixed_empty_right]

theorem local_bound (q : Finset (Grid d)→ℝ) (A : Finset (Grid d))
    (w : d→ℝ) (i : d) (a : ℝ) (r : ℕ) (m : Grid d) (c : ℝ)
    (hc : 0 ≤ c)
    (hraw : |areaInv d (r:ℝ)*rawMixed q w i a r| ≤ c)
    (hcrop : |areaInv d (r:ℝ)*croppedMixed q A w i a r m| ≤ c) :
    |areaInv d (r:ℝ)*localDifference q A w i a r m| ≤ 2*c := by
  unfold localDifference
  rw [mul_sub]
  by_cases hm : m ∈ A
  · rw [hit,ite_eq_left hm,one_mul]
    exact (abs_sub _ _).trans (by linarith)
  · rw [hit,ite_eq_right hm,zero_mul,mul_zero,sub_zero]
    linarith

end Lattice.CropCurvature
