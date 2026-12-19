module

public import Lattice.ColdBound

/-!
# From a finite refined grid to the continuum spectral difference
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical Pointwise InnerProductSpace ComplexConjugate
open Lattice.Crystal Lattice.Rescale
open Lattice.LatticeFourier Lattice.Symbol
open Lattice.ConvexSample (sites)
open Lattice.ColdTight (Op)
open Lattice.Atoms (region)
open Lattice.ColdSpectral (TraceClass word_finite)
open Lattice.ColdTelescope Lattice.ColdBridge
open Continuum.BlockRotation Lattice.ColdCumulant
open Lattice.ColdBound
open Lattice.ColdComparison (model)
open Lattice.ColdBasis (delta)
open Continuum.CutTrace (Represents)
open Continuum.OrthogonalJoin (embed)
namespace Lattice.ColdPassage

variable {ι d : Type*} [Fintype d] [Fintype ι] {D Γ : Set (d → ℝ)} {b : d → ℝ} {r : ℝ}
variable (p : 0 < r) (h : Momentum.Interior b Γ r) (m : MeasurableSet Γ)
    (bd : Bornology.IsBounded Γ) (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (sm : Continuum.GraphWindow.Smooth (region D))

abbrev test (ι : Type*) [Fintype ι] := (ColdPolynomial.cumulant (Finset.univ : Finset ι)).eval

theorem reduce (i : 3 ≤ Fintype.card ι) {A : Op d} {S : (ℝ → ℝ) → ℝ}
    (a : TraceClass A) (u : Represents (embed (sharp b m 1) A) S) :
    operatorCumulant ι (sharp b m) A = (S (test ι) : ℂ) := by
  have z := ColdSpectral.sea_partition_trace (ι:=ι) (Wrapped.measurable b m) a
    (S:=S) (by
      rw [show (multiplier (sea (Wrapped.measurable b m)) * A *
          multiplier (sea (Wrapped.measurable b m))) = embed (sharp b m 1) A from by
            rw [embed,sharp,multiplier_selfAdjoint]; rfl]
      exact u) i
  simpa only [operatorCumulant,word,List.map_map,Function.comp_def,sharp] using! z

include h sm in
theorem exact_value (i : 3 ≤ Fintype.card ι) {L : ℝ} (hL : 1 ≤ L) (t : d → ℝ) :
    operatorDifference ι (sharp b m) (ColdSurface.sample b p bnd L t)
        (ColdAverage.mean b p bnd L) =
      ((SiteTrace.trace (sea (Wrapped.measurable b m)) (test ι) (sites bnd L t) -
        model m bd op bnd L (test ι) : ℝ) : ℂ) := by
  rw [operatorDifference_eq,Complex.ofReal_sub,
    reduce m i (ColdSpectral.sample_traceClass b p bnd L t)
      (ColdComparison.agreement p h m bd bnd L t),
    reduce m i (ColdSpectral.mean_traceClass b p bnd op sm L hL)
      (ColdComparison.represents p h m bd op bnd sm hL)]

include h sm in
theorem estimate (i : 3 ≤ Fintype.card ι)
    {L : ℝ} (hL : 1 ≤ L) {f : (d → ℝ) → ℂ} (z : IntegrableOn f unitCell)
    {e : ℝ} (u : ∀ t ∈ unitCell, areaInv d L * ‖f t - operatorDifference ι (sharp b m)
      (ColdSurface.sample b p bnd L t) (ColdAverage.mean b p bnd L)‖ ≤ e) :
    ‖(areaInv d L:ℂ) * (∫ t in unitCell, f t) -
      (delta bnd (Wrapped.measurable b m) (model m bd op bnd) (test ι) L:ℂ)‖ ≤ e := by
  let q := fun t => areaInv d L * (SiteTrace.trace (sea (Wrapped.measurable b m))
    (test ι) (sites bnd L t) - model m bd op bnd L (test ι))
  have l := zero_lt_one.trans_le hL
  have a : IntegrableOn q unitCell := ColdBasis.delta_integrable op bnd (Wrapped.measurable b m)
    (model m bd op bnd) (test ι) l
  unfold q at a
  have v : IntegrableOn (fun _ : d → ℝ => e) unitCell :=
    integrableOn_const (unitCell_volume (ι:=d) ▸ ENNReal.one_ne_top)
  rw [ColdBasis.delta_integral op bnd (Wrapped.measurable b m)
    (model m bd op bnd) (test ι) l,← integral_complex_ofReal,← integral_const_mul]
  erw [← integral_sub (z.const_mul (areaInv d L:ℂ)) a.ofReal]
  refine (norm_integral_le_of_norm_le v ?_).trans_eq (ShiftTrace.cell_const _)
  filter_upwards [ae_restrict_mem ShiftTrace.cell_measurable] with t ht
  change ‖(areaInv d L:ℂ) * f t - (q t:ℂ)‖ ≤ e
  unfold q
  rw [Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (ShiftTrace.area_nonnegative hL),← exact_value p h m bd op bnd sm i hL t]
  exact u t ht

#print axioms estimate

include h sm in
theorem limit_of_accurate (i : 3 ≤ Fintype.card ι)
    (a : ∀ ε, 0 < ε → ∃ j, Accurate ι b p m j ε) :
    Tendsto (delta bnd (Wrapped.measurable b m) (model m bd op bnd) (test ι)) atTop (𝓝 0) := by
  have hi : 0 < Fintype.card ι := by omega
  obtain ⟨U,V,hu,hv,g⟩ := uniform p m op bnd b sm hi
  rw [Metric.tendsto_nhds]
  intro e he
  have t := budget_nn ι
  let ε := e / (4*(budget ι+1)*(U+1))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨j,hj⟩ := a ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (V/ε)
  have n : 0 < N := by exact_mod_cast (div_nonneg hv hε.le).trans_lt hN
  have s : V / N ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < N),mul_comm]
    exact ((div_lt_iff₀ hε).mp hN).le
  have b₀ : budget ι * (ε*U+V/N) ≤ e/2 := by
    have r : ε*(4*(budget ι+1)*(U+1)) = e := div_mul_cancel₀ _ (by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl s) t).trans ?_
    nlinarith only [r,hε,mul_nonneg hε.le t,mul_nonneg hε.le hu,
      mul_nonneg (mul_nonneg hε.le hu) t]
  have l := Metric.tendsto_nhds.mp (higher b p (sea (Wrapped.measurable b m)) j
    n op bnd sm i) (e/2) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),l] with L hL hl
  rw [dist_zero_right] at hl ⊢
  have u := estimate p h m bd op bnd sm i hL
    (difference_integrable b p (sea (Wrapped.measurable b m)) j op bnd
      (zero_lt_one.trans_le hL) n hi) (g j ε hε.le hj N n L hL)
  rw [norm_sub_rev] at u
  rw [← Complex.norm_real]
  exact (norm_le_norm_add_norm_sub' _ _).trans_lt
    ((add_lt_add_of_lt_of_le hl (u.trans b₀)).trans_eq (add_halves e))

#print axioms limit_of_accurate

end Lattice.ColdPassage
