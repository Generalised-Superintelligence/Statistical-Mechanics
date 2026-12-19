module

public import Lattice.PatternMeasureSmoothing

/-! The averaged twofold-displacement comparison for signed statistics. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise BigOperators
open Lattice.Crystal Lattice.Sampling Lattice.ConvexSample Lattice.Rescale
open Lattice.Pattern Lattice.PatternCompare Lattice.Atoms
namespace Lattice.PatternMeasure

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {q : Finset (d → ℤ) → ℝ} {B W : Finset (d → ℤ)} {h : (d → ℤ) → (d → ℤ)} {M C L : ℝ}

theorem score_stretch_pointwise (A : Finset (d → ℤ)) :
    |areaInv d L * (score q B (stretched h) A - 2*score q B h A)| ≤
      smoothingError q B W (stretched h) L A + stretchError q B W h L A +
        2*smoothingError q B W h L A := by
  let r := areaInv d L
  let w : ℝ := W.card
  let a := r*(score q B (stretched h) A - surrogate q B (stretched h) W A/w)
  let b := r*(surrogate q B (stretched h) W A/w - 2*surrogate q B h W A/w)
  let c := r*(score q B h A - surrogate q B h W A/w)
  have e : r*(score q B (stretched h) A - 2*score q B h A) = a+b-2*c := by
    dsimp [a,b,c]; ring
  change |r*(score q B (stretched h) A - 2*score q B h A)| ≤ |a|+|b|+2*|c|
  rw [e]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
  exact add_le_add (by simpa only [Real.norm_eq_abs] using norm_add_le a b) le_rfl

theorem mean_score_stretch (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (hq : q ∅=0) (hM : 0≤M) (cap : ∀ T, T⊆B → |q T|≤M)
    (hw : W.Nonempty) (p : 0<L) (control : billControl bnd W C L) :
    |areaInv d L * ShiftTrace.mean (score q B (stretched h)) (sites bnd L) -
      2*areaInv d L * ShiftTrace.mean (score q B h) (sites bnd L)| ≤
      2*M*((∑ a ∈ B, ∑ b ∈ B, penalty C L (stretched h b-stretched h a)) +
        2*(∑ a ∈ B, ∑ b ∈ B, penalty C L (h b-h a)) +
        (∑ a ∈ B, stretchPenalty D W L (h a))) := by
  let A := sites bnd L
  let r := areaInv d L
  have hi := ShiftTrace.sites_integrable op bnd p (score q B h)
  have hj := ShiftTrace.sites_integrable op bnd p (score q B (stretched h))
  have eq : r * ShiftTrace.mean (score q B (stretched h)) A -
      2*r*ShiftTrace.mean (score q B h) A =
      ∫ θ in unitCell, r*(score q B (stretched h) (A θ)-2*score q B h (A θ)) := by
    rw [integral_const_mul,integral_sub hj (hi.const_mul 2),integral_const_mul]
    unfold ShiftTrace.mean
    ring
  rw [eq]
  let X := smoothingError q B W (stretched h) L
  let Y := stretchError q B W h L
  let Z := smoothingError q B W h L
  refine abs_integral_le_integral_abs.trans ?_
  have ix := ShiftTrace.sites_integrable op bnd p X
  have iy := ShiftTrace.sites_integrable op bnd p Y
  have iz := ShiftTrace.sites_integrable op bnd p Z
  have iabs : IntegrableOn (fun θ => |r*(score q B (stretched h) (A θ) -
      2*score q B h (A θ))|) unitCell := ((hj.sub (hi.const_mul 2)).const_mul r).abs
  refine (integral_mono iabs ((ix.add iy).add (iz.const_mul 2))
      (fun θ => score_stretch_pointwise (q:=q) (B:=B) (W:=W) (h:=h) (L:=L) (A θ))).trans ?_
  change (∫ θ in unitCell, X (A θ) + Y (A θ) + 2*Z (A θ)) ≤ _
  have ixy : IntegrableOn (fun θ => X (A θ)+Y (A θ)) unitCell := ix.add iy
  have iz' : IntegrableOn (fun θ => 2*Z (A θ)) unitCell := iz.const_mul 2
  rw [integral_add ixy iz',integral_add ix iy,integral_const_mul]
  have hx := mean_smoothing (h:=stretched h) op bnd hq hM cap hw p control
  have hy := mean_stretch (h:=h) op bnd hq hM cap hw p
  have hz := mean_smoothing (h:=h) op bnd hq hM cap hw p control
  refine (add_le_add (add_le_add hx hy) (mul_le_mul_of_nonneg_left hz (by norm_num : 0≤(2:ℝ)))).trans_eq ?_
  ring

#print axioms mean_score_stretch

end Lattice.PatternMeasure
