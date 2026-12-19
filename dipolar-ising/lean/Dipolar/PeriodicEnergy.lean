module

public import Dipolar.ZeroField

/-!
# The periodic Hamiltonian with the constant spin energy removed

A square of side L = n+1 is repeated in both directions. We retain
the interaction with every periodic image. The normalization shifts
the energy by a configuration-independent constant.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Filter
open Dipolar.PlaneKernel Dipolar.SpectralLaw Dipolar.Stationary
open Dipolar.TiledSquare Dipolar.OpenHamiltonian Dipolar.PlaneEnergy

namespace Dipolar.PeriodicEnergy

def relative (n : ℕ) (x : Config) (i a : Site) :=
  spin i x * spin (a+i) (tile n x) - 1
def aligned (J : ℝ) := (∑' a, coupling J a) / 2
def H (n : ℕ) (J : ℝ) (x : Config) :=
  (∑ i ∈ box n, ∑' a, coupling J a * relative n x i a) / 2

theorem summable_cost {w : Site → ℝ} (l : Summable w) (n : ℕ) (x : Config) (i : Site) :
    Summable (fun a => w a * relative n x i a) := by
  have t := weighted (f:=fun a => spin i x * spin (a+i) (tile n x)) l
    (fun a => by simp only [norm_mul,spin_norm,mul_one,le_refl])
  simpa only [relative,mul_sub,mul_one] using t.sub l

theorem density_sum (n : ℕ) (x : Config) (J : ℝ) (a : Site) :
    ∑ i ∈ box n, coupling J a * relative n x i a =
      area n * (coupling J a * pair (law n x) a - coupling J a) := by
  rw [← Finset.mul_sum,pair_eq]
  unfold relative
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  change coupling J a * (_ - area n) = _
  have p := area_pos n
  field_simp

theorem formula (n : ℕ) (J : ℝ) (x : Config) :
    H n J x = area n * (energy (law n x) J 0 - aligned J) := by
  have f := coupling_sum J
  have g := weighted f (SpectralGap.bound_one (correlation (invariant n x)))
  have t := Summable.tsum_finsetSum
    (f:=fun i a => coupling J a * relative n x i a)
    (s:=box n) (fun i _ => summable_cost f n x i)
  rw [H,← t,series (invariant n x),aligned]
  simp_rw [density_sum]
  rw [tsum_mul_left,g.tsum_sub f]
  ring

theorem support (n : ℕ) (x : Config) (P : Config → Prop) :
    (∀ᵐ y ∂law n x, P y) ↔ ∀ i ∈ box n, P (shift i (tile n x)) := by
  have a : ((box n).card:ENNReal)⁻¹ ≠ 0 := by simp
  rw [law,Measure.ae_ennreal_smul_measure_iff a,ae_finsetSum_measure_iff]
  simp only [ae_dirac_eq,Filter.eventually_pure]

theorem invariant_support (n : ℕ) (x : Config) {P : Config → Prop}
    (g : ∀ y, P y → ∀ i, P (shift i y)) :
    (∀ᵐ y ∂law n x, P y) ↔ P (tile n x) := by
  rw [support]
  constructor
  · intro h
    have k : (0:Site) ∈ box n := by
      simp [box,interval,show (0:Site) = (0,0) by rfl]
    simpa only [shift_zero] using h 0 k
  · exact fun p i _ => g _ p i

theorem exact_bound {P : Config → Prop} {J E : ℝ}
    (h : ZeroField.Classifies J E P) (g : ∀ y, P y → ∀ i, P (shift i y))
    (n : ℕ) (x : Config) :
    area n * (E-aligned J) ≤ H n J x ∧
    (H n J x = area n * (E-aligned J) ↔ P (tile n x)) := by
  obtain ⟨l,t⟩ := h.2.2.2 _ inferInstance (invariant n x)
  rw [formula,mul_right_inj' (area_pos n).ne',sub_left_inj,t,invariant_support n x g]
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right l _) (area_pos n).le,Iff.rfl⟩

end Dipolar.PeriodicEnergy
