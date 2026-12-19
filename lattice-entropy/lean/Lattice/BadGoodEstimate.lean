module

public import Lattice.TubeAbsolute
public import Lattice.ShiftTrace

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise
open Lattice.Crystal Lattice.Sampling Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Lattice.ShiftTrace

namespace Lattice.BadGood

variable {d : Type*} [Fintype d]

/-- An individual exit-count statistic has exactly the continuum loss
as its shift mean. -/
theorem crossing_mean {D : Set (d → ℝ)} (op : IsOpen D)
    (bnd : Bornology.IsBounded D) {L : ℝ} (p : 0 < L) (h : d → ℤ) :
    (∫ θ in unitCell, (crossings (sites bnd L θ) h : ℝ)) =
      volumeLoss (L • D) h := by
  have hi := sites_integrable op bnd p (fun A => (crossings A h : ℝ))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => Nat.cast_nonneg _))
    hi.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [finiteCrossings_integral (L • D) (op.smul₀ p.ne').measurableSet
    (sites bnd L) (sampled bnd L) h]
  rfl

def defect {D : Set (d → ℝ)} (bnd : Bornology.IsBounded D) (L : ℝ)
    (h : d → ℤ) (t : d → ℝ) : ℝ :=
  crossingDefect (L • D) (sites bnd L t) (areaInv d L) h

theorem defect_integrable {D : Set (d → ℝ)} (op : IsOpen D)
    (bnd : Bornology.IsBounded D) {L : ℝ} (p : 0 < L) (h : d → ℤ) :
    IntegrableOn (defect bnd L h) unitCell := by
  have hi := sites_integrable op bnd p (fun A => (crossings A h : ℝ))
  exact (hi.sub (integrableOn_const (C := volumeLoss (L • D) h)
    (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top))).const_mul _

theorem defect_mean_zero {D : Set (d → ℝ)} (op : IsOpen D)
    (bnd : Bornology.IsBounded D) {L : ℝ} (p : 0 < L) (h : d → ℤ) :
    (∫ θ in unitCell, defect bnd L h θ) = 0 := by
  have hi := sites_integrable op bnd p (fun A => (crossings A h : ℝ))
  unfold defect crossingDefect
  rw [integral_const_mul,integral_sub hi
      (integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)),
    crossing_mean op bnd p h,cell_const,sub_self,mul_zero]

/-- A lower bound on the signed error, uniform in the shifts, bounds
its mean absolute value. The same trick applies to each displacement
individually, without specifying a Fourier occupation. -/
theorem defect_mean_abs {D : Set (d → ℝ)} (op : IsOpen D)
    (bnd : Bornology.IsBounded D) {L : ℝ} (p : 0 < L) (h : d → ℤ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (lower : ∀ θ ∈ unitCell, -(defect bnd L h θ) ≤ ε) :
    (∫ θ in unitCell, |defect bnd L h θ|) ≤ 2*ε := by
  have hi := defect_integrable op bnd p h
  have hconst : IntegrableOn (fun _ : d → ℝ => 2*ε) unitCell :=
    integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)
  calc
    _ ≤ ∫ θ in unitCell, defect bnd L h θ + 2*ε :=
      setIntegral_mono_on hi.abs (hi.add hconst) cell_measurable (fun θ ht => by
        change |defect bnd L h θ| ≤ defect bnd L h θ + 2*ε
        have hl := lower θ ht
        rw [abs_le]
        constructor <;> linarith)
    _ = _ := by rw [integral_add hi hconst,defect_mean_zero op bnd p h,cell_const,zero_add]

/-- A finite set of signed errors, each with a small uniform negative
part, has small aggregate mean absolute discrepancy. -/
theorem finite_mean_abs {D : Set (d → ℝ)} (op : IsOpen D)
    (bnd : Bornology.IsBounded D) {L : ℝ} (p : 0 < L) (H : Finset (d → ℤ))
    {ε : ℝ} (hε : 0 ≤ ε)
    (lower : ∀ h ∈ H, ∀ θ ∈ unitCell, -(defect bnd L h θ) ≤ ε) :
    (∫ θ in unitCell, ∑ h ∈ H, |defect bnd L h θ|) ≤ (H.card:ℝ)*(2*ε) := by
  rw [integral_finsetSum H (fun h _ => (defect_integrable op bnd p h).abs)]
  calc
    _ ≤ ∑ _h ∈ H, 2*ε := Finset.sum_le_sum (fun h hh =>
      defect_mean_abs op bnd p h hε (lower h hh))
    _ = _ := by simp

/-- If the summed mean absolute defect is smaller than a tolerance,
some shift simultaneously satisfies all the inequalities and any
prescribed almost-everywhere shift condition. -/
theorem exists_good_shift {D : Set (d → ℝ)} (op : IsOpen D)
    (bnd : Bornology.IsBounded D) {L : ℝ} (p : 0 < L) (H : Finset (d → ℤ))
    {δ : ℝ}
    (small : (∫ θ in unitCell, ∑ h ∈ H, |defect bnd L h θ|) < δ)
    {Q : (d → ℝ) → Prop} (hq : ∀ᵐ t ∂(volume.restrict unitCell), Q t) :
    ∃ t ∈ unitCell, Q t ∧ ∀ h ∈ H, |defect bnd L h t| ≤ δ := by
  let g := fun θ : d → ℝ => ∑ h ∈ H, |defect bnd L h θ|
  have hi : IntegrableOn g unitCell :=
    integrable_finsetSum H (fun h _ => (defect_integrable op bnd p h).abs)
  have hconst : IntegrableOn (fun _ : d → ℝ => δ) unitCell :=
    integrableOn_const (unitCell_volume (ι := d) ▸ ENNReal.one_ne_top)
  have hex : ∃ t ∈ unitCell, Q t ∧ g t < δ := by
    by_contra! hn
    have hlow : ∀ᵐ θ ∂(volume.restrict unitCell), δ ≤ g θ := by
      filter_upwards [hq,ae_restrict_mem cell_measurable] with t ht hcell
      exact hn t hcell ht
    have contra := integral_mono_ae hconst hi hlow
    rw [cell_const] at contra
    exact (not_lt_of_ge contra) small
  obtain ⟨t,ht,hQt,hgt⟩ := hex
  refine ⟨t,ht,hQt,?_⟩
  intro h hh
  exact (Finset.single_le_sum (fun _ _ => abs_nonneg _) hh).trans hgt.le

variable [Nonempty d]

/-- At an arbitrarily large integer dilation of a smooth open bounded
region, the mean of any finite collection of absolute exit-count
defects is arbitrarily small. -/
theorem exists_small_scale (D : Set (d → ℝ)) (op : IsOpen D)
    (bnd : Bornology.IsBounded D) (smooth : Continuum.GraphWindow.Smooth (region D))
    (K : ℕ) (H : Finset (d → ℤ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, K < n ∧
      (∫ θ in unitCell, ∑ h ∈ H, |defect bnd (n:ℝ) h θ|) < δ := by
  obtain ⟨σ,hs,M,model⟩ := TubeExpansion.smooth_model op bnd smooth
  let _ : IsFiniteMeasure σ := hs
  obtain ⟨C,hC⟩ := TubeCounting.smooth_bound D op bnd smooth
  let C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  let ε := δ/(2*((H.card:ℝ)+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have heq : ε*(2*((H.card:ℝ)+1)) = δ := div_mul_cancel₀ _ (by positivity)
  have hsmall : (H.card:ℝ)*(2*ε) < δ := by nlinarith
  let J := ∑ h ∈ H, ‖vec h‖
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).comp tendsto_natCast_atTop_atTop
  have err : Tendsto (fun n : ℕ => (C'+3*M)/(n:ℝ)^(1/4:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lim
  have hlarge := lim.eventually_ge_atTop J
  obtain ⟨n,hn,hshort,herr⟩ := ((eventually_gt_atTop K).and
    (hlarge.and (err.eventually (Iio_mem_nhds hε)))).exists
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨n,hn,((finite_mean_abs op bnd (zero_lt_one.trans_le hn') H hε.le ?_)).trans_lt hsmall⟩
  intro h hh θ ht
  have hnorm : ‖vec h‖ ≤ (n:ℝ)^(1/4:ℝ) :=
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) hh).trans hshort
  have bound := TubeAbsolute.short_negative D op bnd σ model hC' hn'
    (sites bnd (n:ℝ) θ)
    (fun a => (hC (n:ℝ) hn' θ ht a).trans (le_max_left _ _)) h hnorm
  exact bound.trans herr.le

#print axioms crossing_mean
#print axioms defect_mean_abs
#print axioms exists_good_shift
#print axioms exists_small_scale

end Lattice.BadGood
