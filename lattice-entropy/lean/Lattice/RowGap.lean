module

public import Lattice.RowStrip
public import Lattice.CrystalIncrement

/-!
# A common quantitative gap for number variance and all positive Rényi orders
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ContDiff
open Lattice.Atoms (region vec)
open Lattice.Crystal (crossings)
open Lattice.ConvexSample (sites)
open Lattice.BadAlternation (Z X)
open Lattice.Rescale (areaInv)
open Lattice.RootLayer (Layer)
open Lattice.LayerPair (rate)
open Lattice.LayerExit (Joint)
open Lattice.CoolCriterion (exits)
open Lattice.ColdVariance (halfArea)
open Lattice.BadUniversal (Sea Statistic Test Split discrepancy)
open Lattice.BadLower (defect real_large)
open Lattice.BadTranslate (zero_cell)
open Lattice.RowRate (Spaced)
open Lattice.RowMarginal (terms spread)
open Lattice.Sampling (weight volumeLoss)
open Lattice.Symbol (coeff filled sea projection)
open Lattice.LayerTransfer (variance)
open Continuum.GraphWindow (Smooth Patch)
open Continuum.GraphWeights (Partition)
open Continuum.GraphArea (area)
open Continuum.Directions (width)
namespace Lattice.RowGap

def gap (E : Sea) : ℝ := spread E / 5

def scale (N : ℕ → ℕ) (j : ℕ) : ℝ := N j

def cost (E : Sea) (r : Z → ℝ) (h : Z) := weight (coeff (filled E)) h * r h

variable {D : Set X} {bd : Bornology.IsBounded D} {N M : ℕ → ℕ}
  {S : Finset (Patch (region D))} {A : Partition S}
  {f : RootNormal.Field D} {σ : Measure (Layer (Fin 2))} {E : Sea}

variable (u : Spaced bd M) (p : ∀ i, 0 < M i)
    (r : Joint bd A (scale M) (fun _ => 0) f σ)

include u p r

theorem comparison (m : MeasurableSet E) :
    gap E ≤ ∑' h, cost E (rate f σ) h := by
  let _ := r.finite
  let w := weight (coeff (filled E))
  have nn (h : Z) : 0 ≤ w h := Complex.normSq_nonneg _
  have s : Summable (cost E (rate f σ)) := by
    apply ((projection m).summable.mul_right (σ.real univ)).of_nonneg_of_le
    · exact fun h => mul_nonneg (nn h) (LayerPair.bound f σ h).1
    exact fun h => mul_le_mul_of_nonneg_left (LayerPair.bound f σ h).2 (nn h)
  have l := (RowMarginal.parseval_line m).mul_right (1/5:ℝ)
  rw [gap,div_eq_mul_one_div,← l.tsum_eq]
  apply l.summable.tsum_le_tsum _ s
  intro h
  unfold terms cost
  split
  · rename_i v
    exact mul_le_mul_of_nonneg_left (RowRate.both u p r h v) (nn h)
  rw [zero_mul]
  exact mul_nonneg (nn h) (LayerPair.bound f σ h).1

omit u p r in
theorem first_variation (A : Partition S) (op : IsOpen D) (sm : Smooth (region D))
    (bd : Bornology.IsBounded D) (large : Tendsto M atTop atTop) (h : Z) :
    Tendsto (fun j => areaInv (Fin 2) (M j) * volumeLoss ((M j:ℝ) • D) h)
      atTop (𝓝 (width (halfArea A) (vec h))) := by
  obtain ⟨K,b⟩ := ColdSample.projected op bd sm A
  simpa using TubeCounting.continuum_ray D op (halfArea A) K b (real_large large) h 1 (by decide)

omit u p r in
theorem zero (A : Partition S) (op : IsOpen D) (sm : Smooth (region D))
    (s : RowTurns.Scales bd N M) (h : Z) :
    exits bd (area A) (scale N) (fun _ => 0) h 0 := by
  have v : Tendsto (fun j => defect bd N j h) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [InsertionLimit.exhaust_eventually h] with j hj
    rw [Real.norm_eq_abs]
    exact s.good j h hj
  unfold exits
  rw [add_zero]
  have w := v.add (first_variation A op sm bd s.largen h)
  rw [zero_add] at w
  apply w.congr
  intro i
  simp only [defect,Sampling.crossingDefect,scale]
  ring

variable (op : IsOpen D) (sm : Smooth (region D)) (large : Tendsto M atTop atTop)

include op sm large

omit u in
theorem variance_limit (m : MeasurableSet E) :
    Tendsto (discrepancy bd (SiteTrace.trace (sea m) variance) ∘ M) atTop
      (𝓝 (∑' h, cost E (rate f σ) h)) := by
  have a (h : Z) : Tendsto (fun j => defect bd M j h) atTop (𝓝 (rate f σ h)) := by
    have t := (r.pairs h).sub (first_variation A op sm bd large h)
    change Tendsto _ atTop (𝓝 (width (halfArea A) (vec h)+rate f σ h -
      width (halfArea A) (vec h))) at t
    rw [add_sub_cancel_left] at t
    apply t.congr
    intro j
    simp only [defect,Sampling.crossingDefect,scale]
    ring
  obtain ⟨C,b⟩ := BadLower.control (bd:=bd) op sm M p
  let w := weight (coeff (filled E))
  have pt (h : Z) := (a h).const_mul (w h)
  have dom (j : ℕ) (h : Z) : ‖w h * defect bd M j h‖ ≤ w h * C := by
    have t : 0 ≤ w h := Complex.normSq_nonneg _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg t]
    exact mul_le_mul_of_nonneg_left (b j h) t
  apply (tendsto_tsum_of_dominated_convergence ((projection m).summable.mul_right C)
    pt (Eventually.of_forall dom)).congr
  exact fun j => (BadLower.eval_var op m M p j).symm

theorem lower (m : MeasurableSet E) {q : Statistic} (t : Test m q) {b : ℝ}
    (l : Tendsto (discrepancy bd q ∘ M) atTop (𝓝 b)) : gap E ≤ b := by
  apply (comparison u p r m).trans
  have z := variance_limit p r op sm large m
  rcases t with rfl|⟨α,ha,rfl⟩
  · exact (tendsto_nhds_unique z l).le
  have h := DiscrepancyBounds.filled op bd sm m ha (real_large large)
    (θ:=fun _ => 0) (fun _ => zero_cell)
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨_,_,a⟩ := h ε e
  rw [← sub_le_iff_le_add]
  exact le_of_tendsto_of_tendsto (z.sub_const ε) l (a.mono fun _ x => x.2.1)

#print axioms lower

end Lattice.RowGap
