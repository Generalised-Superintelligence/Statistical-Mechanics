module

public import Lattice.CrossPolyCounts
public import Lattice.WarmWalkLimit
public import Lattice.WarmOuterMean

/-! Interior and exterior monomial limits for flat-boundary windows. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical BigOperators
open Lattice.Crystal Lattice.Symbol Lattice.ConvexSample Lattice.Rescale Lattice.Atoms
open Lattice.SamplingPoly
namespace Lattice.CrossPoly

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ} {D : Set (d → ℝ)}

def surfaceTerm (A : Cover (region D)) (a : UnitAddTorus d → ℝ)
    (n : ℕ) (z : Fin n → d → ℤ) : ℂ :=
  if (∑ i, z i)=0 then ColdWalk.mass (coeff a) z *
    Complex.ofReal (∫ u, MultiLoss.peak (ColdLoss.vectors z (WarmWalk.blocks n)) u ∂area A) else 0

theorem warm_monomial_limit (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (regular : interior (closure (region D)) = region D) (A : Cover (region D))
    (ha : Occupation a) (hc : Summable (fun h => (1+‖vec h‖)*‖coeff a h‖)) (n : ℕ) :
    Summable (fun z => ‖surfaceTerm A a n z‖) ∧
    Tendsto (fun L : ℝ => areaInv d L *
      (∫ θ in unitCell, SiteTrace.excess ha (fun t => t^n) (sites bnd L θ))) atTop
      (𝓝 (-(∑' z, surfaceTerm A a n z).re)) := by
  let F (L : ℝ) (z : Fin n → d → ℤ) : ℂ :=
    if (∑ i, z i)=0 then ColdWalk.mass (coeff a) z *
      Complex.ofReal (areaInv d L * ColdLoss.avgLoss bnd L z (WarmWalk.blocks n)) else 0
  have hlim (z : Fin n → d → ℤ) : Tendsto (fun L => F L z) atTop (𝓝 (surfaceTerm A a n z)) := by
    by_cases hz : (∑ i, z i)=0
    · simpa only [F,surfaceTerm,ite_eq_left hz,Function.comp_def] using
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp (loss_individual_limit op bnd regular A z (WarmWalk.blocks n))).const_mul
          (ColdWalk.mass (coeff a) z))
    · simp only [F,surfaceTerm,ite_eq_right hz]
      exact tendsto_const_nhds
  obtain ⟨C,hC,H⟩ := count_domination (ι:=Fin n) op bnd (show FlatBoundary (region D) from ⟨A.F,A.unit,fun x hx => A.contains x hx⟩)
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
          mul_le_mul_of_nonneg_left ((H z (WarmWalk.blocks n) (WarmWalk.blocks_partition n) L hL).1) (norm_nonneg _)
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
    (WarmWalk.mean_excess_loss op bnd ha (ColdMean.summable_coeff_norm (fun _=> norm_nonneg _) hc) n hL).symm

def exteriorTerm (A : Cover (region D)) (a : UnitAddTorus d → ℝ)
    (n : ℕ) (z : Fin n → d → ℤ) : ℂ :=
  if (∑ i, z i)=0 then ColdWalk.mass (coeff a) z *
    Complex.ofReal (∫ u, MultiLoss.peak ((ColdLoss.vectors z (WarmWalk.blocks n)).image Neg.neg) u ∂area A)
  else 0

theorem exteriorTerm_real (A : Cover (region D)) {n : ℕ}
    (h : Summable (fun z => ‖surfaceTerm A a n z‖)) :
    (∑' z, exteriorTerm A a n z).re = (∑' z, surfaceTerm A a n z).re := by
  let f (z : Fin n → d → ℤ) :=
    ∫ u, MultiLoss.peak (ColdLoss.vectors z (WarmWalk.blocks n)) u ∂area A
  have e (z : Fin n → d → ℤ) :
      surfaceTerm A a n z = ColdMean.closedMass (coeff a) z * (f z:ℂ) := by
    unfold surfaceTerm ColdMean.closedMass
    by_cases hz : ∑ i, z i=0 <;> simp [hz,f]
  have g (z : Fin n → d → ℤ) :
      exteriorTerm A a n z = ColdMean.closedMass (coeff a) z * (f (-z):ℂ) := by
    unfold exteriorTerm ColdMean.closedMass
    by_cases hz : ∑ i, z i=0 <;> simp [hz,f,WarmOuterMean.vectors_neg]
  simp_rw [e,g]
  exact WarmOuterMean.real_tsum_neg a f (h.of_norm.congr e)

theorem exterior_monomial_limit (op : IsOpen D) (bnd : Bornology.IsBounded D)
    (regular : interior (closure (region D)) = region D) (A : Cover (region D))
    (ha : Occupation a) (hc : Summable (fun h => (1+‖vec h‖)*‖coeff a h‖)) (n : ℕ) :
    Summable (fun z => ‖exteriorTerm A a n z‖) ∧
    Tendsto (fun L : ℝ => areaInv d L *
      (∫ θ in unitCell, WarmOuterMean.exteriorExcess a n (sites bnd L θ))) atTop
      (𝓝 (-(∑' z, surfaceTerm A a n z).re)) := by
  let F (L : ℝ) (z : Fin n → d → ℤ) : ℂ :=
    if (∑ i, z i)=0 then ColdWalk.mass (coeff a) z *
      Complex.ofReal (areaInv d L * WarmGainCount.avgGain bnd L z (WarmWalk.blocks n)) else 0
  have hlim (z : Fin n → d → ℤ) : Tendsto (fun L => F L z) atTop (𝓝 (exteriorTerm A a n z)) := by
    by_cases hz : (∑ i, z i)=0
    · simpa only [F,exteriorTerm,ite_eq_left hz,Function.comp_def] using
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (gain_individual_limit op bnd regular A z (WarmWalk.blocks n))).const_mul
          (ColdWalk.mass (coeff a) z))
    · simp only [F,exteriorTerm,ite_eq_right hz]
      exact tendsto_const_nhds
  obtain ⟨C,hC,H⟩ := count_domination (ι:=Fin n) op bnd (show FlatBoundary (region D) from ⟨A.F,A.unit,fun x hx => A.contains x hx⟩)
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
          mul_le_mul_of_nonneg_left (H z (WarmWalk.blocks n) (WarmWalk.blocks_partition n) L hL).2
            (norm_nonneg _)
        _ = _ := by ring
    · simp only [F,ite_eq_right hz,norm_zero,B]
      exact mul_nonneg hC (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  have hsur : Summable (fun z => ‖exteriorTerm A a n z‖) :=
    hs.of_nonneg_of_le (fun z=>norm_nonneg _) (fun z=>
      le_of_tendsto_of_tendsto (hlim z).norm tendsto_const_nhds (hb.mono fun L h => h z))
  refine ⟨hsur,?_⟩
  have ht := tendsto_tsum_of_dominated_convergence hs hlim hb
  have hr := (Complex.continuous_re.continuousAt.tendsto.comp ht).neg
  rw [exteriorTerm_real A (warm_monomial_limit op bnd regular A ha hc n).1] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  simpa only [Function.comp_def,F,Complex.ofReal_mul] using
    (WarmOuterMean.mean_excess_gain op bnd (ColdMean.summable_coeff_norm (fun _=> norm_nonneg _) hc) n hL).symm

end Lattice.CrossPoly
#print axioms Lattice.CrossPoly.warm_monomial_limit
#print axioms Lattice.CrossPoly.exterior_monomial_limit
