module

public import Dipolar.SharpSymbol
public import Dipolar.CheckerSelection

/-!
# Plaquettes at the first staggered tie

At the first tie every axial line costs at least the alternating
line energy. Thus the entire mixed-symbol lower bound is available
to charge against unbalanced plaquettes.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open Dipolar.PlaneKernel Dipolar.Torus Dipolar.SpectralDensity Dipolar.SpectralLaw
open Dipolar.SpectralGap Dipolar.PlaneEnergy Dipolar.Stationary
open Dipolar.GibbsStability
namespace Dipolar.StrongPlaquette

abbrev c₁ := CheckerSelection.tie

theorem gap (t : Space) :
    91/200 * square t ≤ ∑' a, interaction a * product a t := by
  obtain ⟨x,y,e,f⟩ := transverse t
  simp_rw [e,f]
  exact SharpSymbol.gap x y

theorem correlation_gap (c : Correlation C) :
    (91/200:ℝ) * cost C ≤ ∑' a, interaction a * excess C a := by
  obtain ⟨ν,p⟩ := exists_law c
  have i := int_product ν
  have s := summable_norm ν
  rw [← square_eq p,← integral_const_mul]
  refine (integral_mono ((square_integrable ν).const_mul _) (sum_integrable i s) gap).trans_eq ?_
  rw [← integral_tsum_of_summable_integral_norm i s]
  simp_rw [paired c p]
  have r := excess_sum c
  have rr : Summable (fun a => interaction (reflect a) * excess C (reflect a)) :=
    r.comp_injective reflect.injective
  rw [tsum_div_const,r.tsum_add rr]
  rw [reflect.tsum_eq (fun a => interaction a * excess C a)]
  ring

variable {μ : Measure Config} [IsProbabilityMeasure μ]

theorem axial_lower (inv : Invariant μ) (v : Bool) :
    first c₁ ≤ lineEnergy μ c₁ v := by
  have w : LinePhase.band true c₁ 1 := (widths (by decide : 0 < 1) true).mpr (.inl rfl)
  rw [← LineGain.unit]
  exact (LinePhase.minimum w (inv (AxialSum.along v 1)) bit_meas).2.2.1

theorem stationary (inv : Invariant μ) :
    bulk neel c₁ + 91/400 * cost (pair μ) ≤ energy μ c₁ 0 := by
  rw [physical inv]
  unfold PlaneEnergy.residual
  linarith only [correlation_gap (correlation inv),axial_lower inv false,axial_lower inv true]

end Dipolar.StrongPlaquette
