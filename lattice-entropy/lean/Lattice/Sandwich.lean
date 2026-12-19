module

public import Lattice.LastSite
public import Continuum.Dilation

/-!
# A relative bound for every displacement and every shift

Place a contracted and an expanded copy of the cut around a ball
center. Their samples at any other shift bracket the original sample.
The last-site injection compares the crossing counts. Averaging the
two outer counts gives a relative estimate in terms of continuum loss.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open Lattice.Crystal Lattice.Sampling Lattice.LastSite
open Continuum.Dilation
namespace Lattice.Sandwich

variable {d : Type*} [Fintype d] {S : Set (d → ℝ)} {θ φ c : d → ℝ}
    {A : Finset (d → ℤ)} {u : ℝ}

theorem difference (a : θ ∈ unitCell) (b : φ ∈ unitCell) : ‖θ-φ‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  obtain ⟨l,r⟩ := a i (mem_univ i)
  obtain ⟨s,t⟩ := b i (mem_univ i)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

theorem cell_volume : volume (unitCell : Set (d → ℝ)) = 1 := by
  simp [unitCell,volume_pi,Measure.pi_pi]

theorem cell_meas : MeasurableSet (unitCell : Set (d → ℝ)) :=
  .pi Set.countable_univ fun _ _ => measurableSet_Ico

theorem upper_count (h : d → ℤ) (m : MeasurableSet S) (b : Bornology.IsBounded S)
    (incl : ∀ φ ∈ unitCell, ∀ i ∈ A, latticeCast i + φ ∈ S) (row : solid A h) :
    (crossings A h:ℝ) ≤ volumeLoss S h := by
  obtain ⟨B,sample⟩ := finiteSamples_of_bounded S b
  have e : (crossings A h : ENNReal) ≤ volume (leave S (latticeCast h)) := by
    unfold leave
    rw [← finiteCrossings_integral S m B sample h]
    calc
      _ = ∫⁻ _φ in (unitCell : Set (d → ℝ)), (crossings A h:ENNReal) := by
        rw [setLIntegral_const,cell_volume,mul_one]
      _ ≤ _ := by
        apply setLIntegral_mono' cell_meas
        intro φ hφ
        exact Nat.cast_le.mpr (monotone row fun i hi =>
          (sample φ hφ i).mpr (incl φ hφ i hi))
  have f : volume (leave S (latticeCast h)) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset b.measure_lt_top.ne
  exact (ENNReal.toReal_natCast _).symm.trans_le (ENNReal.toReal_mono f e)

theorem lower_count (h : d → ℤ) (m : MeasurableSet S) (b : Bornology.IsBounded S)
    (cv : Convex ℝ S) (incl : ∀ φ ∈ unitCell, ∀ i, latticeCast i + φ ∈ S → i ∈ A) :
    volumeLoss S h ≤ (crossings A h:ℝ) := by
  obtain ⟨B,sample⟩ := finiteSamples_of_bounded S b
  have e : volume (leave S (latticeCast h)) ≤ (crossings A h:ENNReal) := by
    unfold leave
    rw [← finiteCrossings_integral S m B sample h]
    calc
      _ ≤ ∫⁻ _φ in (unitCell : Set (d → ℝ)), (crossings A h:ENNReal) := by
        apply setLIntegral_mono' cell_meas
        intro φ hφ
        exact Nat.cast_le.mpr (convex_monotone cv (sample φ hφ)
          (fun i hi => incl φ hφ i ((sample φ hφ i).mp hi)) h)
      _ = _ := by rw [setLIntegral_const,cell_volume,mul_one]
  exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) e).trans_eq (ENNReal.toReal_natCast _)

theorem relative (cv : Convex ℝ S) (op : IsOpen S) (b : Bornology.IsBounded S)
    (p : 0 < u) (lt : u < 1) (ball : Metric.closedBall c u⁻¹ ⊆ S)
    (ht : θ ∈ unitCell) (sample : ∀ i, i ∈ A ↔ latticeCast i + θ ∈ S) (h : d → ℤ) :
    (1-u) ^ Fintype.card d * volumeLoss S h ≤ (crossings A h:ℝ) ∧
    (crossings A h:ℝ) ≤ (1+u) ^ Fintype.card d * volumeLoss S h := by
  have margin (v : d → ℝ) (hv : ‖v‖ ≤ 1) : c + u⁻¹ • v ∈ S := by
    apply ball
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,
      norm_smul_of_nonneg (by positivity : 0 ≤ u⁻¹)]
    exact mul_le_of_le_one_right (by positivity) hv
  have hi := upper volume (le_add_of_nonneg_right p.le) cv b.measure_lt_top c (latticeCast h)
  have lo := lower volume (sub_pos.mpr lt) (sub_le_self _ p.le) cv b.measure_lt_top c (latticeCast h)
  rw [Module.finrank_pi] at hi lo
  constructor
  · refine lo.trans (lower_count h (opened op c (sub_pos.mpr lt)).measurableSet
      (bounded b _ _) (convex cv _ _) ?_)
    intro φ hφ i hx
    apply (sample i).mpr
    simpa only [add_assoc,add_sub_cancel] using inner cv p lt hx (margin _ (difference ht hφ))
  · refine le_trans (upper_count h (opened op c (show 0 < 1+u by positivity)).measurableSet
      (bounded b _ _) ?_ (convex_rows cv sample h)) hi
    intro φ hφ i hx
    simpa only [add_assoc,add_sub_cancel] using
      outer cv p ((sample i).mp hx) (margin _ (difference hφ ht))

end Lattice.Sandwich
