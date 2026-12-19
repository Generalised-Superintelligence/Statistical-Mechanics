module

public import Lattice.TubeCounting

/-!
# Integrability of a finite-sample statistic

Every bounded sample is a subset of a common finite candidate set.
On the unit cell each candidate's membership is measurable. Therefore
even an arbitrary real statistic of finite site sets has an integrable
shift average.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample
namespace Lattice.ShiftTrace

variable {d : Type*} [Fintype d]

def mean (q : Finset (d → ℤ) → ℝ) (A : (d → ℝ) → Finset (d → ℤ)) : ℝ :=
  ∫ θ in unitCell, q (A θ)

theorem cell_measurable : MeasurableSet (unitCell : Set (d → ℝ)) :=
  .pi Set.countable_univ fun _ _ => measurableSet_Ico

theorem cell_const (c : ℝ) : (∫ _ : d → ℝ in unitCell, c) = c := by
  rw [setIntegral_const,Measure.real,unitCell_volume]
  simp

private theorem candidate_box (D : Set (d → ℝ)) (bounded : Bornology.IsBounded D) :
    ∃ F : Finset (d → ℤ), ∀ θ ∈ unitCell, ∀ n : d → ℤ,
      latticeCast n + θ ∈ D → n ∈ F := by
  have hb : ∀ i : d, ∃ r : ℝ, ∀ x ∈ ((fun f : d → ℝ => f i) '' D), ‖x‖ ≤ r :=
    fun i => isBounded_iff_forall_norm_le.mp (bounded.image_eval i)
  choose r hr using hb
  let m : d → ℤ := fun i => ⌈r i+1⌉
  let box : Finset (d → ℤ) := Fintype.piFinset fun i => Finset.Icc (-m i) (m i)
  refine ⟨box, ?_⟩
  intro θ hθ n hn
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hcoord := hr i ((latticeCast n + θ) i) ⟨latticeCast n + θ, hn, rfl⟩
  change ‖(n i : ℝ) + θ i‖ ≤ r i at hcoord
  rw [Real.norm_eq_abs,abs_le] at hcoord
  obtain ⟨lo,hi⟩ := hθ i (Set.mem_univ i)
  have hm : r i+1 ≤ (m i : ℝ) := Int.le_ceil _
  exact ⟨by exact_mod_cast (show -(m i : ℝ) ≤ (n i : ℝ) by linarith [hcoord.1]),
    by exact_mod_cast (show (n i : ℝ) ≤ (m i : ℝ) by linarith [hcoord.2])⟩

private theorem filtered_measurable (D : Set (d → ℝ)) (hm : MeasurableSet D)
    (F : Finset (d → ℤ)) (q : Finset (d → ℤ) → ℝ) :
    Measurable (fun θ : d → ℝ => q (F.filter fun n => latticeCast n + θ ∈ D)) := by
  induction F using Finset.induction_on generalizing q with
  | empty => simp
  | @insert x F hx ih =>
    have e : (fun θ : d → ℝ => q ((insert x F).filter fun n => latticeCast n + θ ∈ D)) =
        fun θ : d → ℝ => if latticeCast x + θ ∈ D then
          q (insert x (F.filter fun n => latticeCast n + θ ∈ D))
        else q (F.filter fun n => latticeCast n + θ ∈ D) := by
      funext θ
      rw [Finset.filter_insert]
      split <;> simp_all
    rw [e]
    exact Measurable.ite (hm.preimage (measurable_const.add measurable_id))
      (ih (fun B => q (insert x B))) (ih q)

/-- The statistic need not satisfy any growth or regularity assumption. -/
theorem sample_integrable (D : Set (d → ℝ)) (hm : MeasurableSet D)
    (bounded : Bornology.IsBounded D) (A : (d → ℝ) → Finset (d → ℤ))
    (sample : ∀ θ ∈ unitCell, ∀ n, n ∈ A θ ↔ latticeCast n + θ ∈ D)
    (q : Finset (d → ℤ) → ℝ) :
    IntegrableOn (fun θ => q (A θ)) unitCell := by
  obtain ⟨F,hF⟩ := candidate_box D bounded
  let B := fun θ : d → ℝ => F.filter fun n => latticeCast n + θ ∈ D
  let C := ∑ s ∈ F.powerset, |q s|
  have m : Measurable (fun θ => q (B θ)) := filtered_measurable D hm F q
  have hi : IntegrableOn (fun _ : d → ℝ => C) unitCell :=
    integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)
  have hB : IntegrableOn (fun θ => q (B θ)) unitCell := by
    refine hi.mono' m.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun s _ => abs_nonneg (q s))
      (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  refine hB.congr_fun (fun θ hθ => ?_) cell_measurable
  have e : B θ = A θ := by
    ext n
    rw [sample θ hθ n,Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hF θ hθ n h,h⟩⟩
  exact congrArg q e

theorem sites_integrable {D : Set (d → ℝ)} (op : IsOpen D)
    (bnd : Bornology.IsBounded D) {L : ℝ} (p : 0 < L)
    (q : Finset (d → ℤ) → ℝ) :
    IntegrableOn (fun θ => q (sites bnd L θ)) unitCell :=
  sample_integrable (L • D) (op.smul₀ p.ne').measurableSet (bnd.smul₀ L)
    (sites bnd L) (sampled bnd L) q

theorem mean_sub (q q₀ : Finset (d → ℤ) → ℝ) (A : (d → ℝ) → Finset (d → ℤ))
    (h : IntegrableOn (fun θ => q (A θ)) unitCell)
    (h₀ : IntegrableOn (fun θ => q₀ (A θ)) unitCell) :
    mean (fun S => q S-q₀ S) A = mean q A - mean q₀ A :=
  integral_sub h h₀

/-- A uniform bound against every shift of the sample also bounds the
distance to the shift mean, since the cell has unit mass. -/
theorem against_mean (q : Finset (d → ℤ) → ℝ) (A : (d → ℝ) → Finset (d → ℤ))
    (h : IntegrableOn (fun θ => q (A θ)) unitCell) (θ : d → ℝ) (r C : ℝ)
    (bound : ∀ φ ∈ unitCell, |r*(q (A θ)-q (A φ))| ≤ C) :
    |r*(q (A θ)-mean q A)| ≤ C := by
  have hc : IntegrableOn (fun _ : d → ℝ => q (A θ)) unitCell :=
    integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)
  have H : (∫ φ in unitCell, r*(q (A θ)-q (A φ))) = r*(q (A θ)-mean q A) := by
    rw [integral_const_mul,integral_sub hc h,cell_const,mean]
  rw [← H,← Real.norm_eq_abs]
  have M : IntegrableOn (fun _ : d → ℝ => C) unitCell :=
    integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)
  refine (norm_integral_le_of_norm_le M ?_).trans_eq (cell_const C)
  filter_upwards [ae_restrict_mem cell_measurable] with φ hφ
  simpa only [Real.norm_eq_abs] using bound φ hφ

#print axioms sample_integrable
#print axioms against_mean

end Lattice.ShiftTrace
