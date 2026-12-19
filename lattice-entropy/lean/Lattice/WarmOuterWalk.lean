module

public import Lattice.WarmWalkMean
public import Lattice.WarmOuterWalkCount

/-!
# Exterior monomial response under an arbitrary exhaustion

Deleting a finite region changes a closed walk precisely when at least one
of its translated vertices meets that region. The resulting bulk-subtracted
exterior trace converges to the sum over the affected exterior origins.
-/

@[expose] public section
noncomputable section
open Filter Topology UnitAddTorus MeasureTheory
open scoped Classical
open Lattice.Crystal Lattice.Symbol
namespace Lattice.WarmOuterWalk

variable {d : Type*} [Fintype d] {a : UnitAddTorus d → ℝ}

theorem finite_trace_delta (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖))
    (E U : Finset (d → ℤ)) (p : ℕ) :
    SiteTrace.trace ha (fun x => x^p) (U\E) - SiteTrace.trace ha (fun x => x^p) U + E.card * ∫ t, a t^p =
      -(∑' z : Fin p → d → ℤ, ColdMean.closedMass (coeff a) z *
        Complex.ofReal (removedCount E U z (WarmWalk.blocks p)-(E.card:ℝ))).re := by
  have hsmall := WarmWalk.summable_retained hc (U\E) p
  have hbig := WarmWalk.summable_retained hc U p
  have hM := (ColdMean.closedMass_summable (ι:=Fin p) hc).of_norm.mul_right (E.card:ℂ)
  rw [SiteTrace.trace_pow,SiteTrace.trace_pow,← Complex.sub_re,← Complex.ofReal_re (E.card*∫ t, a t^p),
    ← Complex.add_re,Complex.ofReal_mul,Complex.ofReal_natCast,
    WarmWalk.trace_retained ha hc (U\E) p,WarmWalk.trace_retained ha hc U p,
    ← WarmWalk.closed_mass_bulk ha hc p,mul_comm (E.card:ℂ),← tsum_mul_right,
    ← hsmall.tsum_sub hbig,← (hsmall.sub hbig).tsum_add hM,← Complex.neg_re,← tsum_neg]
  congr 1
  apply tsum_congr
  intro z
  rw [removedCount_eq,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_natCast,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  have e : @SDiff.sdiff _ (@Finset.instSDiff (d → ℤ) (Classical.decEq _)) U E =
      @SDiff.sdiff _ (@Finset.instSDiff (d → ℤ) Fintype.decidablePiFintype) U E :=
    congrArg (fun i => @SDiff.sdiff _ (@Finset.instSDiff (d → ℤ) i) U E) (Subsingleton.elim _ _)
  simp only [e]
  ring

theorem outer_limit_and_summability (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖))
    (E : Finset (d → ℤ)) (U : ℕ → Finset (d → ℤ))
    (hU : ∀ i, ∀ᶠ n in atTop, i ∈ U n) (p : ℕ) :
    Summable (fun z : Fin p → d → ℤ =>
      ‖ColdMean.closedMass (coeff a) z * (WarmGainCount.gainCount E z (WarmWalk.blocks p):ℂ)‖) ∧
    Tendsto (fun n => SiteTrace.trace ha (fun x => x^p) (U n\E)
      - SiteTrace.trace ha (fun x => x^p) (U n) + E.card * ∫ t, a t^p) atTop
      (𝓝 (-(∑' z : Fin p → d → ℤ, ColdMean.closedMass (coeff a) z *
        (WarmGainCount.gainCount E z (WarmWalk.blocks p):ℂ)).re)) := by
  let F (n : ℕ) (z : Fin p → d → ℤ) := ColdMean.closedMass (coeff a) z *
    Complex.ofReal (removedCount E (U n) z (WarmWalk.blocks p)-(E.card:ℝ))
  let g (z : Fin p → d → ℤ) := ColdMean.closedMass (coeff a) z *
    Complex.ofReal (WarmGainCount.gainCount E z (WarmWalk.blocks p))
  let C : ℝ := ((p:ℝ)+2)*E.card
  have hlim (z : Fin p → d → ℤ) : Tendsto (fun n => F n z) atTop (𝓝 (g z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [removedCount_eventually E U hU z (WarmWalk.blocks p)] with n he
    simp [F,g,he]
  have hs := (ColdMean.closedMass_summable (ι:=Fin p) hc).mul_right C
  have hb : ∀ᶠ n in atTop, ∀ z, ‖F n z‖ ≤ ‖ColdMean.closedMass (coeff a) z‖*C := by
    apply Eventually.of_forall
    intro n z
    dsimp only [F]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ |removedCount E (U n) z (WarmWalk.blocks p)|+|(E.card:ℝ)| := abs_sub _ _
      _ ≤ ((p:ℝ)+1)*E.card+E.card := by
        rw [abs_of_nonneg (show 0 ≤ (E.card:ℝ) by positivity)]
        apply add_le_add_left
        simpa [WarmWalk.blocks_length] using removedCount_bound E (U n) z (WarmWalk.blocks p)
      _ = C := by unfold C; ring
  have hg : Summable (fun z => ‖g z‖) :=
    hs.of_nonneg_of_le (fun z => norm_nonneg _) (fun z =>
      le_of_tendsto_of_tendsto (hlim z).norm tendsto_const_nhds (hb.mono fun n h => h z))
  refine ⟨hg,?_⟩
  have ht := tendsto_tsum_of_dominated_convergence hs hlim hb
  have hr := (Complex.continuous_re.continuousAt.tendsto.comp ht).neg
  refine hr.congr ?_
  intro n
  exact (finite_trace_delta ha hc E (U n) p).symm

theorem outer_limit (ha : Occupation a) (hc : Summable (fun h => ‖coeff a h‖))
    (E : Finset (d → ℤ)) (U : ℕ → Finset (d → ℤ))
    (hU : ∀ i, ∀ᶠ n in atTop, i ∈ U n) (p : ℕ) :
    Tendsto (fun n => SiteTrace.trace ha (fun x => x^p) (U n\E)
      - SiteTrace.trace ha (fun x => x^p) (U n) + E.card * ∫ t, a t^p) atTop
      (𝓝 (-(∑' z : Fin p → d → ℤ, ColdMean.closedMass (coeff a) z *
        (WarmGainCount.gainCount E z (WarmWalk.blocks p):ℂ)).re)) :=
  (outer_limit_and_summability ha hc E U hU p).2

#print axioms outer_limit_and_summability

end Lattice.WarmOuterWalk
