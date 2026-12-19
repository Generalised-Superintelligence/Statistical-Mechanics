module

public import Lattice.ColdSurface

/-!
# Averaging the surface expansion in operator norm
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Continuum.RankBound (Cost)
open Continuum.RankExpansion (Resolves)
open Lattice.Crystal Lattice.Rescale
open Lattice.ColdRank
open Lattice.LatticeFourier (Torus basis)
open Lattice.Symbol
open UnitAddTorus
open Lattice.ColdCutoff (cutoff phase lifted)
open Lattice.ColdDecay (c)
open Continuum.Multipliers (Acts)
open Lattice.ColdPad
open Lattice.ColdProjection (proj)
open Lattice.ColdMatrix (select)
open Lattice.ConvexSample (sites)
open Lattice.ColdSurface
open Lattice.Atoms (region)
namespace Lattice.ColdAverage

variable {d : Type*} [Fintype d] {r : ℝ} {D : Set (d → ℝ)}
variable (b : d → ℝ) (p : 0 < r) (bnd : Bornology.IsBounded D)
variable (L : ℝ) (V : (d → ℤ) → Finset (d → ℤ))

def mean : Torus d →L[ℂ] Torus d :=
  ∫ t in unitCell, sample b p bnd L t

def coefficients : Entry V :=
  fun z => ∫ t in unitCell, entry b p bnd L V t z

def unitOp (z : Index V) :=
  rankOne ℂ (basis d (z.2.val + z.1.1)) (basis d (z.2.val + z.1.2))

theorem atom (z : Index V) (a : ℂ) : ‖a • unitOp V z‖ ≤ ‖a‖ :=
  rank_norm a ((basis d).orthonormal.norm_eq_one _).le ((basis d).orthonormal.norm_eq_one _).le

theorem cell_finite : IsFiniteMeasure (volume.restrict (unitCell : Set (d → ℝ))) := by
  constructor
  rw [Measure.restrict_apply_univ,unitCell_volume]
  exact ENNReal.one_lt_top

variable {L V} {C : ℝ}

theorem integrable (op : IsOpen D) (hp : 0 < L) (h : Cover bnd L V C) :
    IntegrableOn (sample b p bnd L) unitCell := by
  let := cell_finite (d:=d)
  have m : AEStronglyMeasurable (fun t => sample b p bnd L t - common b p bnd L)
      (volume.restrict unitCell) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (f:=fun S : Finset (Index V) =>
      fun t => ∑ z ∈ S, entry b p bnd L V t z • unitOp V z)
    · intro S
      exact Finset.aestronglyMeasurable_fun_sum S fun z _ =>
        (ColdSurface.measurable b p bnd L V op hp z).smul aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with t ht
    exact rank_sum b p bnd h ht
  have a : AEStronglyMeasurable (sample b p bnd L) (volume.restrict unitCell) := by
    exact (m.add (aestronglyMeasurable_const (b:=common b p bnd L))).congr
      (ae_of_all _ fun _ => sub_add_cancel _ _)
  exact (integrable_const (1:ℝ)).mono' a (ae_of_all _ fun t =>
    ColdProjection.frame_bound _ _ _ _)

theorem norm_mean : ‖mean b p bnd L‖ ≤ 1 := by
  let := cell_finite (d:=d)
  refine (norm_integral_le_of_norm_le_const (C:=(1:ℝ)) (ae_of_all _ fun t =>
    ColdProjection.frame_bound b p (sites bnd L t) t)).trans ?_
  simp [Measure.real,unitCell_volume]

theorem bounded {w : (d → ℤ) → ℝ} (g : ∀ t ∈ unitCell, ∀ h, ‖c b p t h‖ ≤ w h) :
    Bounded w (coefficients b p bnd L V) := by
  let := cell_finite (d:=d)
  intro z
  unfold coefficients
  refine (norm_integral_le_of_norm_le_const (C:=w z.1.1 * w z.1.2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with t ht
    exact entry_bound b p bnd L V (g t ht) z
  simp [Measure.real,unitCell_volume]

theorem expansion (op : IsOpen D) (hp : 0 < L) (h : Cover bnd L V C) :
    mean b p bnd L - common b p bnd L = matrix (basis d) (coefficients b p bnd L V) := by
  let := cell_finite (d:=d)
  obtain ⟨w,a,g,_⟩ := ColdDecay.uniform b p zero_lt_one
  let F := fun (z : Index V) (t : d → ℝ) =>
    entry b p bnd L V t z • unitOp V z
  have e : HasSum (fun z => ∫ t in unitCell, F z t)
      (∫ t in unitCell, sample b p bnd L t - common b p bnd L) := by
    apply hasSum_integral_of_dominated_convergence (F:=F)
      (fun z _ => w z.1.1 * w z.1.2)
    · exact fun z => (ColdSurface.measurable b p bnd L V op hp z).smul aestronglyMeasurable_const
    · intro z
      filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with t ht
      exact (atom V z _).trans (entry_bound b p bnd L V (g t ht) z)
    · exact ae_of_all _ fun _ => (majorant bnd h a).1
    · exact integrable_const _
    filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with t ht
    exact rank_sum b p bnd h ht
  rw [integral_sub (integrable b p bnd op hp h) (integrable_const _),
    setIntegral_const,Measure.real,unitCell_volume,ENNReal.toReal_one,one_smul] at e
  exact e.tsum_eq.symm.trans (tsum_congr fun z => integral_smul_const _ _)

#print axioms expansion

/-- The price of the entire shift fluctuation grows at most as area
at every positive exponent up to one. The common interior cancels. -/
theorem uniform (op : IsOpen D) (sm : Continuum.GraphWindow.Smooth (region D))
    {q : ℝ} (hq : 0 < q) (q₁ : q ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L : ℝ, 1 ≤ L → ∀ t ∈ unitCell,
      Cost (sample b p bnd L t - mean b p bnd L) q (M / areaInv d L) := by
  obtain ⟨C,c,s⟩ := covers bnd sm
  obtain ⟨w,a,g,_⟩ := ColdDecay.uniform b p hq
  refine ⟨2*C*price w q,mul_nonneg (by positivity) (price_nn a),?_⟩
  intro L hL t ht
  obtain ⟨V,h⟩ := s L hL
  have e : ∀ i, ‖basis d i‖ ≤ 1 := fun i => ((basis d).orthonormal.norm_eq_one i).le
  have v := estimate a h.small hq q₁ (basis d) e _ (entry_bound b p bnd L V (g t ht))
  have u := estimate a h.small hq q₁ (basis d) e _ (bounded (L:=L) b p bnd g)
  rw [← expand b p bnd h ht] at v
  rw [← expansion b p bnd op (zero_lt_one.trans_le hL) h] at u
  have dff := Continuum.RankBound.sub v u
  rw [sub_sub_sub_cancel_right] at dff
  exact Continuum.RankBound.mono dff (le_of_eq (by ring))

#print axioms uniform

end Lattice.ColdAverage
