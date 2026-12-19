module

public import Lattice.PatternCompare
public import Lattice.ShiftTraceMean
public import Lattice.Atoms

/-! Exact averaged crossing counts and normalization of the smoothing bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise BigOperators
open Lattice.Crystal Lattice.Sampling Lattice.ConvexSample Lattice.Rescale
open Lattice.Pattern Lattice.PatternCompare Lattice.Atoms
namespace Lattice.PatternMeasure

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}

theorem mean_crossings (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0<L) (y : d → ℤ) :
    (∫ θ in unitCell, (crossings (sites bnd L θ) y:ℝ)) = volumeLoss (L • D) y := by
  have hi := ShiftTrace.sites_integrable op bnd p (fun A => (crossings A y:ℝ))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Nat.cast_nonneg _)
    hi.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [finiteCrossings_integral (L • D) (op.smul₀ p.ne').measurableSet
    (sites bnd L) (sampled bnd L) y]
  rfl

theorem mean_crossingDefect (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0<L) (r : ℝ) (y : d → ℤ) :
    (∫ θ in unitCell, crossingDefect (L • D) (sites bnd L θ) r y) = 0 := by
  unfold crossingDefect
  rw [integral_const_mul,integral_sub
    (ShiftTrace.sites_integrable op bnd p (fun A => (crossings A y:ℝ)))
    (ShiftTrace.sites_integrable op bnd p (fun _ => volumeLoss (L • D) y)),
    mean_crossings op bnd p,ShiftTrace.cell_const,sub_self,mul_zero]

def penalty (C L : ℝ) (y : d → ℤ) :=
  C*(1+‖vec y‖)^2/L^(1/4:ℝ)

def billControl (bnd : Bornology.IsBounded D) (W : Finset (d → ℤ)) (C L : ℝ) : Prop :=
  ∀ θ ∈ unitCell, ∀ y : d → ℤ,
    areaInv d L * bill W (sites bnd L θ) y / (W.card:ℝ) ≤
      2*crossingDefect (L • D) (sites bnd L θ) (areaInv d L) y + penalty C L y

def smoothingError (q : Finset (d → ℤ) → ℝ) (B W : Finset (d → ℤ))
    (h : (d → ℤ) → (d → ℤ)) (L : ℝ) (A : Finset (d → ℤ)) : ℝ :=
  |areaInv d L * (score q B h A - surrogate q B h W A / (W.card:ℝ))|

theorem smoothing_pointwise {q : Finset (d → ℤ) → ℝ} {B W : Finset (d → ℤ)}
    {h : (d → ℤ) → (d → ℤ)} {M C L : ℝ} {bnd : Bornology.IsBounded D}
    (hq : q ∅=0) (hM : 0≤M) (cap : ∀ T, T ⊆ B → |q T|≤M)
    (hw : W.Nonempty) (p : 0<L) (control : billControl bnd W C L) (θ : d → ℝ) (hθ : θ∈unitCell) :
    smoothingError q B W h L (sites bnd L θ) ≤
      2*M * ∑ a ∈ B, ∑ b ∈ B,
        (2*crossingDefect (L • D) (sites bnd L θ) (areaInv d L) (h b-h a) +
          penalty C L (h b-h a)) := by
  let A := sites bnd L θ
  let r := areaInv d L
  let w : ℝ := W.card
  have hw' : 0<w := by change 0 < (W.card:ℝ); exact_mod_cast hw.card_pos
  have hr : 0≤r := by unfold r areaInv; positivity
  have hs := (PatternCompare.smoothing hq hM cap W A h).2
  have eq : r*(score q B h A-surrogate q B h W A/w) =
      (r/w)*(w*score q B h A-surrogate q B h W A) := by field_simp
  change |r*(score q B h A-surrogate q B h W A/w)| ≤ _
  rw [eq,abs_mul,abs_of_nonneg (div_nonneg hr hw'.le)]
  refine ((mul_le_mul_of_nonneg_left hs (div_nonneg hr hw'.le)).trans ?_)
  have H : (r/w)*(2*M*∑ a ∈ B, ∑ b ∈ B, bill W A (h b-h a)) =
      2*M*∑ a ∈ B, ∑ b ∈ B, r*bill W A (h b-h a)/w := by
    rw [mul_left_comm (r/w),Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [H]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
    (by positivity)
  exact control θ hθ (h b-h a)

#print axioms mean_crossingDefect
#print axioms smoothing_pointwise

end Lattice.PatternMeasure
