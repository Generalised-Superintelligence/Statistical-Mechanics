module

public import Lattice.CropSecondGeometry
public import Lattice.CropSecondScore

/-! Exact second difference of the normalized crop statistic. -/

@[expose] public section
noncomputable section
open Set Function
open scoped Classical BigOperators Pointwise
open Lattice.CropBox Lattice.Pattern Continuum.WidthChange
namespace Lattice.CropSecond

variable {d : Type*} [Fintype d] {q : Finset (Grid d) → ℝ}

theorem second_eq (hq : q ∅=0) (hI : Invariant q) (A : Finset (Grid d))
    (w : d → ℝ) (i : d) {a : ℝ} (ha : 1≤a) (r : ℕ) :
    Continuum.WidthChange.second (value q A r) w i a =
      (∑' m, mixedLocal q (low w i a r) (high w i a r) (middle w i a r) A m) /
        (r:ℝ)^Fintype.card d := by
  rw [mixed_sum hq, partition,low_middle_eq w i ha r,high_middle_eq w i ha r,middle_eq w i ha r,
    score_translate hq hI, score_translate hq hI]
  unfold Continuum.WidthChange.second value
  ring

theorem second_eq_and_summable (hq : q ∅=0) (hI : Invariant q) (A : Finset (Grid d))
    (w : d → ℝ) (i : d) {a : ℝ} (ha : 1≤a) (r : ℕ) :
    Summable (fun m => |mixedLocal q (low w i a r) (high w i a r) (middle w i a r) A m|) ∧
    Continuum.WidthChange.second (value q A r) w i a =
      (∑' m, mixedLocal q (low w i a r) (high w i a r) (middle w i a r) A m) /
        (r:ℝ)^Fintype.card d :=
  ⟨mixed_abs_summable hq _ _ _ A,second_eq hq hI A w i ha r⟩

#print axioms second_eq_and_summable

end Lattice.CropSecond
