module

public import Lattice.PatternMeasureCore

/-! Average estimates for the smoothing and stretching errors. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise BigOperators
open Lattice.Crystal Lattice.Sampling Lattice.ConvexSample Lattice.Rescale
open Lattice.Pattern Lattice.PatternCompare Lattice.Atoms
namespace Lattice.PatternMeasure

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {q : Finset (d → ℤ) → ℝ} {B W : Finset (d → ℤ)} {h : (d → ℤ) → (d → ℤ)} {M C L : ℝ}

theorem mean_smoothing (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (hq : q ∅=0) (hM : 0≤M) (cap : ∀ T, T ⊆ B → |q T|≤M)
    (hw : W.Nonempty) (p : 0<L) (control : billControl bnd W C L) :
    (∫ θ in unitCell, smoothingError q B W h L (sites bnd L θ)) ≤
      2*M * ∑ a ∈ B, ∑ b ∈ B, penalty C L (h b-h a) := by
  let F (a b : d → ℤ) (A : Finset (d → ℤ)) :=
    2*crossingDefect (L • D) A (areaInv d L) (h b-h a) + penalty C L (h b-h a)
  have hi := ShiftTrace.sites_integrable op bnd p (smoothingError q B W h L)
  have hj := ShiftTrace.sites_integrable op bnd p
    (fun A => 2*M*∑ a ∈ B, ∑ b ∈ B, F a b A)
  refine (integral_mono_ae hi hj ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with θ hθ
    exact smoothing_pointwise (h:=h) hq hM cap hw p control θ hθ
  rw [integral_const_mul,integral_finsetSum B
    (fun a _ => ShiftTrace.sites_integrable op bnd p (fun A => ∑ b ∈ B, F a b A))]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum B (fun b _ => ShiftTrace.sites_integrable op bnd p (F a b))]
  apply Finset.sum_congr rfl
  intro b _
  unfold F
  rw [integral_add ((ShiftTrace.sites_integrable op bnd p
    (fun A => crossingDefect (L • D) A (areaInv d L) (h b-h a))).const_mul 2)
    (ShiftTrace.sites_integrable op bnd p (fun _ => penalty C L (h b-h a))),
    integral_const_mul,mean_crossingDefect op bnd p,ShiftTrace.cell_const,mul_zero,zero_add]

def stretched (h : (d → ℤ) → (d → ℤ)) := fun i => h i+h i

def stretchError (q : Finset (d → ℤ) → ℝ) (B W : Finset (d → ℤ))
    (h : (d → ℤ) → (d → ℤ)) (L : ℝ) (A : Finset (d → ℤ)) :=
  |areaInv d L * (surrogate q B (stretched h) W A / (W.card:ℝ) -
    2*surrogate q B h W A / (W.card:ℝ))|

def stretchPenalty (D : Set (d → ℝ)) (W : Finset (d → ℤ)) (L : ℝ) (y : d → ℤ) :=
  4*(crossings W y:ℝ)/(W.card:ℝ)*areaInv d L*volumeLoss (L • D) y

theorem stretch_pointwise (hq : q ∅=0) (hM : 0≤M) (cap : ∀ T, T⊆B → |q T|≤M)
    (hw : W.Nonempty) (p : 0<L) (A : Finset (d → ℤ)) :
    stretchError q B W h L A ≤ 2*M*∑ a ∈ B,
      (4*(crossings W (h a):ℝ)/(W.card:ℝ)*areaInv d L)*(crossings A (h a):ℝ) := by
  let r := areaInv d L
  let w : ℝ := W.card
  have hw' : 0<w := by change 0<(W.card:ℝ); exact_mod_cast hw.card_pos
  have hr : 0≤r := by unfold r areaInv; positivity
  have hs := PatternCompare.stretch hq hM cap W A h
  have eq : r*(surrogate q B (stretched h) W A/w-2*surrogate q B h W A/w) =
      (r/w)*(surrogate q B (stretched h) W A-2*surrogate q B h W A) := by field_simp
  change |r*(surrogate q B (stretched h) W A/w-2*surrogate q B h W A/w)| ≤ _
  rw [eq,abs_mul,abs_of_nonneg (div_nonneg hr hw'.le)]
  refine (mul_le_mul_of_nonneg_left hs (div_nonneg hr hw'.le)).trans_eq ?_
  rw [mul_left_comm (r/w),Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem mean_stretch (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (hq : q ∅=0) (hM : 0≤M) (cap : ∀ T, T⊆B → |q T|≤M)
    (hw : W.Nonempty) (p : 0<L) :
    (∫ θ in unitCell, stretchError q B W h L (sites bnd L θ)) ≤
      2*M*∑ a ∈ B, stretchPenalty D W L (h a) := by
  let c (a : d → ℤ) := 4*(crossings W (h a):ℝ)/(W.card:ℝ)*areaInv d L
  let F (A : Finset (d → ℤ)) := 2*M*∑ a ∈ B, c a*(crossings A (h a):ℝ)
  have hi := ShiftTrace.sites_integrable op bnd p (stretchError q B W h L)
  have hj := ShiftTrace.sites_integrable op bnd p F
  refine (integral_mono hi hj (fun θ => stretch_pointwise (h:=h) hq hM cap hw p _)).trans_eq ?_
  unfold F
  rw [integral_const_mul,integral_finsetSum B (fun a _ => ShiftTrace.sites_integrable op bnd p
    (fun A => c a*(crossings A (h a):ℝ)))]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul,mean_crossings op bnd p]
  rfl

#print axioms mean_smoothing
#print axioms mean_stretch

end Lattice.PatternMeasure
