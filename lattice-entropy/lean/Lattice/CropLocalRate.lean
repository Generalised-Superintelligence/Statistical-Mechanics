module

public import Lattice.CropLocalRateTransfer
public import Lattice.PatternFluctuation

/-! Uniform local drift and fluctuation rates for a statistic with
a cardinality bound, including convergence at individually controlled
shifts. -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Real
open scoped Classical Pointwise
open Lattice.Crystal Lattice.ConvexSample Lattice.Rescale Lattice.Atoms Lattice.Sampling
open Lattice.Pattern Lattice.CropBox
open Continuum.WidthOperator
open Continuum.Directions Continuum.SpectralBody

namespace Lattice.CropLocalRate

variable {d : Type*} [Fintype d]

/-- A single constant controls both the dyadic mean drift and the
shift-averaged absolute fluctuation, uniformly in the finite statistic
under its volume bound. -/
theorem uniform (D : Set (d → ℝ)) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ν : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure ν] {K H J : ℝ}
    (model : Models (angular (region D)) ν K)
    (hH : ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ y,
      |crossingDefect (L • D) (sites bd L θ) (areaInv d L) y| ≤ H)
    (hJ : ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
      areaInv d L*distance (sites bd L θ) (sites bd L φ) ≤ J)
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Finset (Grid d) → ℝ, q ∅ = 0 →
      (∀ A, |q A| ≤ V*A.card) → ∀ L : ℝ, 1 ≤ L → ∀ n : ℕ, 1 ≤ n →
      |areaInv d (2*L)*ShiftTrace.mean (fun B => estimate q B n) (sites bd (2*L)) -
        areaInv d L*ShiftTrace.mean (fun B => estimate q B n) (sites bd L)| ≤
        C*(n:ℝ)^(3*Fintype.card d+2:ℕ)/L^(1/4:ℝ) ∧
      (∫ θ in unitCell, |areaInv d L*(estimate q (sites bd L θ) n -
        ShiftTrace.mean (fun B => estimate q B n) (sites bd L))|) ≤
        C*(n:ℝ)^(3*Fintype.card d+2:ℕ)/L^(1/4:ℝ) := by
  obtain ⟨U,hU,drift⟩ := PatternDyadic.drift op bd model hH
  obtain ⟨W,hW,fluct⟩ := PatternFluctuation.mean_absolute D op bd ν model hH hJ
  let C := (2:ℝ)^Fintype.card d*(price d U V+price d W V)
  have hPU : 0 ≤ price d U V := price_nonneg hU hV
  have hPW : 0 ≤ price d W V := price_nonneg hW hV
  refine ⟨C,by unfold C; positivity,?_⟩
  intro q hq cap L hL n hn
  have lp := zero_lt_one.trans_le hL
  have dz : 0 < L^(1/4:ℝ) := rpow_pos_of_pos lp _
  have lr : 1 ≤ radius d n := radius_ge_one hn
  have hDrift (w : d → ℝ) (hw : Valid w) :
      |areaInv d (2*L)*ShiftTrace.mean (fun B => value q B n w) (sites bd (2*L)) -
        areaInv d L*ShiftTrace.mean (fun B => value q B n w) (sites bd L)| ≤
        price d U V*(n:ℝ)^(3*Fintype.card d+2:ℕ)/L^(1/4:ℝ) :=
    width_drift (sites bd (2*L)) (sites bd L) (areaInv d (2*L)) (areaInv d L)
      hU hV hn hw dz
      (drift L hL (radius d n) lr (rect n w) (fun a ha => rect_radius n hw ha)
        (V*(rect n w).card) (by positivity) q hq (fun A hA => cap_rect q hV cap n w A hA))
  have hFluct (w : d → ℝ) (hw : Valid w) :
      (∫ θ in unitCell, |areaInv d L*(value q (sites bd L θ) n w -
        ShiftTrace.mean (fun B => value q B n w) (sites bd L))|) ≤
        price d W V*(n:ℝ)^(3*Fintype.card d+2:ℕ)/L^(1/4:ℝ) :=
    width_integrated (sites bd L) (areaInv d L) hW hV hn hw dz
      (fluct L hL (radius d n) lr (rect n w) (fun a ha => rect_radius n hw ha)
        (V*(rect n w).card) (by positivity) q hq (fun A hA => cap_rect q hV cap n w A hA))
  have hd := CropTransfer.mean_sites_compare q q op op bd bd (by positivity : 0 < 2*L)
    lp n n (areaInv d (2*L)) (areaInv d L) hDrift
  have hf := scaled_integrated q (sites bd L) n
    (fun w => ShiftTrace.sites_integrable op bd lp (fun B => value q B n w))
    (areaInv d L) hFluct
  have hC₁ : (2:ℝ)^Fintype.card d*price d U V ≤ C :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hC₂ : (2:ℝ)^Fintype.card d*price d W V ≤ C :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨hd.trans ?_,hf.trans ?_⟩
  · calc
      _ = ((2:ℝ)^Fintype.card d*price d U V)*(n:ℝ)^(3*Fintype.card d+2:ℕ)/L^(1/4:ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (by positivity)) dz.le
  · calc
      _ = ((2:ℝ)^Fintype.card d*price d W V)*(n:ℝ)^(3*Fintype.card d+2:ℕ)/L^(1/4:ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (by positivity)) dz.le

/-- Individual shifts obey the corresponding bound at the exponent of
their short-displacement discrepancy estimate. -/
theorem pointwise (D : Set (d → ℝ)) (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ν : Measure (Sphere (EuclideanSpace ℝ d))) [IsFiniteMeasure ν] {K H J : ℝ}
    (model : Models (angular (region D)) ν K)
    (hH : ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ y,
      |crossingDefect (L • D) (sites bd L θ) (areaInv d L) y| ≤ H)
    (hJ : ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ φ ∈ unitCell,
      areaInv d L*distance (sites bd L θ) (sites bd L φ) ≤ J)
    {β H' : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1/4)
    (hshort : ∀ L : ℝ, 1 ≤ L → ∀ θ ∈ unitCell, ∀ y, ‖vec y‖ ≤ L^β →
      |crossingDefect (L • D) (sites bd L θ) (areaInv d L) y| ≤ H'/L^β)
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Finset (Grid d) → ℝ, q ∅ = 0 →
      (∀ A, |q A| ≤ V*A.card) → ∀ L : ℝ, 1 ≤ L → ∀ n : ℕ, 1 ≤ n →
      ∀ θ ∈ unitCell, |areaInv d L*(estimate q (sites bd L θ) n -
        ShiftTrace.mean (fun B => estimate q B n) (sites bd L))| ≤
        C*(n:ℝ)^(3*Fintype.card d+2:ℕ)/L^β := by
  obtain ⟨W,hW,fluct⟩ := PatternFluctuation.pointwise D op bd ν model hH hJ hβ hβ1 hshort
  let C := (2:ℝ)^Fintype.card d*price d W V
  have hP : 0 ≤ price d W V := price_nonneg hW hV
  refine ⟨C,by unfold C; positivity,?_⟩
  intro q hq cap L hL n hn θ hθ
  have lp := zero_lt_one.trans_le hL
  have lr : 1 ≤ radius d n := radius_ge_one hn
  have hz : 0 < L^β := rpow_pos_of_pos lp _
  have hFluct (w : d → ℝ) (hw : Valid w) :
      |areaInv d L*(value q (sites bd L θ) n w -
        ShiftTrace.mean (fun B => value q B n w) (sites bd L))| ≤
        price d W V*(n:ℝ)^(3*Fintype.card d+2:ℕ)/L^β :=
    width_pointwise (sites bd L) (areaInv d L) θ hW hV hn hw hz
      (fluct L hL (radius d n) lr (rect n w) (fun a ha => rect_radius n hw ha)
        (V*(rect n w).card) (by positivity) q hq (fun A hA => cap_rect q hV cap n w A hA) θ hθ)
  have hf := scaled_pointwise q (sites bd L) n
    (fun w => ShiftTrace.sites_integrable op bd lp (fun B => value q B n w))
    (areaInv d L) θ hFluct
  exact hf.trans_eq (by unfold C; ring)

#print axioms uniform
#print axioms pointwise

end Lattice.CropLocalRate
