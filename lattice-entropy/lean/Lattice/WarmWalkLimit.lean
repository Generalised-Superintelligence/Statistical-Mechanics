module

public import Lattice.WarmWalkMean

/-!
# The area-order mean for monomial traces

The first moment of the Fourier coefficients dominates each normalized
lost-origin count, allowing dominated convergence over the closed walks.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical BigOperators
open Lattice.Crystal Lattice.Symbol Lattice.ConvexSample Lattice.Rescale Lattice.Atoms
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
namespace Lattice.WarmWalk

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}

def surfaceTerm {S : Finset (Patch (region D))} (A : Partition S) (a : UnitAddTorus d → ℝ)
    (n : ℕ) (z : Fin n → d → ℤ) : ℂ :=
  if (∑ i, z i)=0 then ColdWalk.mass (coeff a) z *
    Complex.ofReal (∫ u, MultiLoss.peak (ColdLoss.vectors z (blocks n)) u ∂area A) else 0

theorem monomial_limit_and_summability (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (smooth : Smooth (region D)) {S : Finset (Patch (region D))} (A : Partition S)
    (ha : Occupation a) (hc : Summable (fun h => (1+‖vec h‖)*‖coeff a h‖)) (n : ℕ) :
    Summable (fun z => ‖surfaceTerm A a n z‖) ∧
    Tendsto (fun L : ℝ => areaInv d L *
      (∫ θ in unitCell, SiteTrace.excess ha (fun t => t^n) (sites bnd L θ))) atTop
      (𝓝 (-(∑' z, surfaceTerm A a n z).re)) := by
  let F (L : ℝ) (z : Fin n → d → ℤ) : ℂ :=
    if (∑ i, z i)=0 then ColdWalk.mass (coeff a) z *
      Complex.ofReal (areaInv d L * ColdLoss.avgLoss bnd L z (blocks n)) else 0
  have hlim (z : Fin n → d → ℤ) : Tendsto (fun L => F L z) atTop (𝓝 (surfaceTerm A a n z)) := by
    by_cases hz : (∑ i, z i)=0
    · simpa only [F,surfaceTerm,ite_eq_left hz,Function.comp_def] using
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp (ColdLoss.individual_limit op bnd A z (blocks n))).const_mul
          (ColdWalk.mass (coeff a) z))
    · simp only [F,surfaceTerm,ite_eq_right hz]
      exact tendsto_const_nhds
  obtain ⟨C,hC,H⟩ := ColdLoss.domination_abs (ι:=Fin n) op bnd smooth
  let B (z : Fin n → d → ℤ) := C*(‖ColdWalk.mass (coeff a) z‖ * ∑ i, ‖vec (z i)‖)
  have hs : Summable B := (ColdMean.mass_moment (ι:=Fin n) (fun _ => norm_nonneg _) hc).mul_left C
  have hb : ∀ᶠ L in atTop, ∀ z, ‖F L z‖ ≤ B z := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    intro z
    by_cases hz : (∑ i, z i)=0
    · dsimp only [F,B]
      rw [ite_eq_left hz,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ ‖ColdWalk.mass (coeff a) z‖ * (C*(∑ i, ‖vec (z i)‖)) :=
          mul_le_mul_of_nonneg_left (H z (blocks n) (blocks_partition n) L hL) (norm_nonneg _)
        _ = _ := by ring
    · simp only [F,ite_eq_right hz,norm_zero,B]
      exact mul_nonneg hC (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  have hsur : Summable (fun z => ‖surfaceTerm A a n z‖) :=
    hs.of_nonneg_of_le (fun z=>norm_nonneg _) (fun z=>
      le_of_tendsto_of_tendsto (hlim z).norm tendsto_const_nhds (hb.mono fun L h => h z))
  refine ⟨hsur,?_⟩
  have ht := tendsto_tsum_of_dominated_convergence hs hlim hb
  have hr := (Complex.continuous_re.continuousAt.tendsto.comp ht).neg
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  simpa only [Function.comp_def,F,Complex.ofReal_mul] using
    (mean_excess_loss op bnd ha (ColdMean.summable_coeff_norm (fun _=> norm_nonneg _) hc) n hL).symm

#print axioms monomial_limit_and_summability

end Lattice.WarmWalk
