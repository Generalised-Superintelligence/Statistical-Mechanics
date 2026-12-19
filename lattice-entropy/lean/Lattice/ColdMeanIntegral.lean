module

public import Lattice.ColdMeanWeight
public import Lattice.ShiftTraceMean

/-! Interchanging a shift mean with an absolutely convergent walk sum. -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Filter Topology
open Lattice.Crystal Lattice.ConvexSample
namespace Lattice.ColdMean

variable {d : Type*} [Fintype d] {D : Set (d → ℝ)}
  {Z : Type*} [Countable Z]

theorem integrate_mass_count (op : IsOpen D) (bnd : Bornology.IsBounded D)
    {L : ℝ} (p : 0 < L) (m : Z → ℂ) (hm : Summable (fun z => ‖m z‖))
    (q : Finset (d → ℤ) → Z → ℝ) {C : ℝ}
    (b : ∀ A z, |q A z| ≤ C*A.card) :
    (∫ θ in unitCell, ∑' z, m z * (q (sites bnd L θ) z : ℂ)) =
      ∑' z, m z * ((∫ θ in unitCell, q (sites bnd L θ) z) : ℂ) := by
  let A := sites bnd L
  let μ := volume.restrict (unitCell : Set (d → ℝ))
  have hi (z : Z) : Integrable (fun θ => q (A θ) z) μ :=
    ShiftTrace.sites_integrable op bnd p (fun S => q S z)
  have hN : Integrable (fun θ => ((A θ).card:ℝ)) μ :=
    ShiftTrace.sites_integrable op bnd p (fun S => S.card)
  have hf (z : Z) : Integrable (fun θ => m z * (q (A θ) z : ℂ)) μ :=
    (hi z).ofReal.const_mul (m z)
  have s : Summable (fun z => ∫ θ, ‖m z * (q (A θ) z : ℂ)‖ ∂μ) := by
    apply (hm.mul_right (C * ∫ θ, ((A θ).card:ℝ) ∂μ)).of_nonneg_of_le
    · intro z
      exact integral_nonneg (fun _ => norm_nonneg _)
    · intro z
      have h := integral_mono_ae (hf z).norm (hN.const_mul (‖m z‖*C)) <|
        ae_of_all μ fun θ => by
          change ‖m z * (q (A θ) z : ℂ)‖ ≤ ‖m z‖ * C * (A θ).card
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
          exact mul_le_mul_of_nonneg_left (b (A θ) z) (norm_nonneg _)
      simpa only [integral_const_mul,mul_assoc] using h
  change (∫ θ, ∑' z, m z * (q (A θ) z : ℂ) ∂μ) =
    ∑' z, m z * ((∫ θ, q (A θ) z ∂μ) : ℂ)
  rw [← integral_tsum_of_summable_integral_norm hf s]
  apply tsum_congr
  intro z
  rw [integral_const_mul,integral_complex_ofReal]

#print axioms integrate_mass_count

end Lattice.ColdMean
