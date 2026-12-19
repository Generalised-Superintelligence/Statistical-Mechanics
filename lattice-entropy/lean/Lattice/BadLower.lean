module

public import Lattice.BadTwo

/-!
# A lower bound from one Fourier mode without assuming convergence
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical Pointwise
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Continuum.Directions (width)
open Continuum.Renyi (entropy)
open Continuum.TraceExcess (weight)
open Lattice.Atoms (region vec)
open Lattice.ConvexSample (sites)
open Lattice.Rescale (areaInv)
open Lattice.Crystal Lattice.Symbol
open Lattice.ShiftTrace (mean)
open Lattice.ColdComparison (model)
open Lattice.Sampling (volumeLoss)
open Lattice.BadDisk (horizontal horizontalSecond)
open Lattice.BadResidual (Available Periodic)
open Lattice.BadTranslate
open Lattice.ColdVariance (halfArea)
open Lattice.BadAlternation (osc Z X)
open Lattice.InsertionLimit (exhaust exhaust_eventually)
open Lattice.BadTwo (Scales)
open Lattice.Sampling (crossingDefect)
open Lattice.SamplingFloor (error)
open Lattice.LayerTransfer (variance)
namespace Lattice.BadLower

/-- A positive contribution at one mode survives after summing, provided
the negative part disappears at every fixed mode. -/
theorem isolate {G : Type*} (w : G → ℝ) (nn : ∀ k, 0 ≤ w k) (ws : Summable w)
    (e : ℕ → G → ℝ) {C : ℝ} (b : ∀ n k, |e n k| ≤ C)
    (sign : ∀ k, Tendsto (fun n => max (-(e n k)) 0) atTop (𝓝 0)) (h : G)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, w h * e n h - ε ≤ ∑' k, w k * e n k := by
  let g := fun n k => w k * max (-(e n k)) 0
  have d (n : ℕ) (k : G) : ‖g n k‖ ≤ w k * C := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nn k) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((neg_le_abs _).trans (b n k)) ((abs_nonneg _).trans (b n k))) (nn k)
  have z : Tendsto (fun n => ∑' k, g n k) atTop (𝓝 0) := by
    have a (k : G) : Tendsto (fun n => g n k) atTop (𝓝 0) := by
      simpa only [g,mul_zero] using (sign k).const_mul (w k)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (ws.mul_right C) a (Eventually.of_forall d)
  filter_upwards [z.eventually (gt_mem_nhds p)] with n hn
  have s : Summable (fun k => w k * e n k) := by
    apply (ws.mul_right C).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nn k)]
    exact mul_le_mul_of_nonneg_left (b n k) (nn k)
  have t : Summable (g n) := (ws.mul_right C).of_norm_bounded (d n)
  have pos (k : G) : 0 ≤ w k * e n k + g n k := by
    unfold g
    rw [← mul_add]
    exact mul_nonneg (nn k) (by linarith [le_max_left (-(e n k)) (0:ℝ)])
  have j := (s.add t).le_tsum h (fun k _ => pos k)
  rw [s.tsum_add t] at j
  have gh : 0 ≤ g n h := mul_nonneg (nn _) (le_max_right _ _)
  change (∑' k, g n k) < ε at hn
  linarith

variable {D : Set X} {bd : Bornology.IsBounded D} {N M : ℕ → ℕ}
variable {S : Finset (Patch (region D))} (A : Partition S)
    (op : IsOpen D) (sm : Smooth (region D)) (u : Scales bd N M)

def defect (bd : Bornology.IsBounded D) (M : ℕ → ℕ) (j : ℕ) (k : Z) :=
  crossingDefect ((M j:ℝ) • D) (sites bd (M j) 0) (areaInv (Fin 2) (M j)) k

theorem real_large {N : ℕ → ℕ} (l : Tendsto N atTop atTop) :
    Tendsto (fun j => (N j:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp l

theorem unit {N : ℕ → ℕ} (p : ∀ j, 0 < N j) (j : ℕ) :
    1 ≤ (N j:ℝ) := by exact_mod_cast p j

include op sm

theorem control (L : ℕ → ℕ) (p : ∀ j, 0 < L j) :
    ∃ C : ℝ, ∀ j k, |defect bd L j k| ≤ C := by
  obtain ⟨C,hC⟩ := TubeCounting.smooth_bound D op bd sm
  exact ⟨C,fun j k => hC _ (unit p j) _ zero_cell k⟩

include A u

theorem sign (k : Z) :
    Tendsto (fun j => max (-(defect bd M j k)) 0) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := control (bd:=bd) op sm M u.posm
  obtain ⟨K,hK⟩ := ColdSample.projected op bd sm A
  exact Amplification.negative_part (fun j => (M j:ℝ) • D) (fun j => sites bd (M j) 0)
    (fun j => areaInv (Fin 2) (M j)) (fun j => by unfold areaInv; positivity) k hC
    (TubeCounting.continuum_ray D op (halfArea A) K hK (real_large u.largem) k)

/-- The long step cannot run below its geometric limit. The forced
returns therefore produce an excess of at least 1/20 on the short step. -/
theorem horizontal_gap {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ j in atTop, 1/20 - ε ≤ defect bd M j horizontal := by
  obtain ⟨K,hK⟩ := ColdSample.projected op bd sm A
  have ray := TubeCounting.continuum_ray D op (halfArea A) K hK
    (real_large u.largem) horizontal
  let v := width (halfArea A) (vec horizontal)
  let b := fun j h => areaInv (Fin 2) (M j) * volumeLoss ((M j:ℝ) • D) h
  have x : Tendsto (fun j => b j horizontal) atTop (𝓝 v) := by
    simpa [v,b] using ray 1 (by decide)
  have y : Tendsto (fun j => b j horizontalSecond) atTop (𝓝 (2*v)) := by
    simpa [v,b,two_smul,BadAlternation.double_step] using ray 2 (by decide)
  filter_upwards [(sign A op sm u horizontalSecond).eventually (gt_mem_nhds p),
    x.eventually (gt_mem_nhds (show v < v+ε/4 by linarith)),
    y.eventually (lt_mem_nhds (show 2*v-ε/4 < 2*v by linarith))] with j t xj yj
  have bnd : (M j:ℝ) + 10*(crossings (sites bd (M j) 0) horizontalSecond : ℝ) ≤
      20*(crossings (sites bd (M j) 0) horizontal : ℝ) := by exact_mod_cast u.bad j
  have hp : 0 < (M j:ℝ) := by exact_mod_cast u.posm j
  have e : areaInv (Fin 2) (M j) * (M j:ℝ) = 1 := by
    simp only [areaInv,Fintype.card_fin]
    field_simp
  have low := (le_max_left (-(defect bd M j horizontalSecond)) 0).trans_lt t
  have H := mul_le_mul_of_nonneg_left bnd (show 0 ≤ areaInv (Fin 2) (M j) by
    unfold areaInv; positivity)
  unfold b at xj yj
  unfold defect crossingDefect at low ⊢
  linarith only [low,xj,yj,H,e,p]

omit A u sm in
theorem eval_var {E : Set (UnitAddTorus (Fin 2))} (m : MeasurableSet E)
    (L : ℕ → ℕ) (p : ∀ j, 0 < L j) (j : ℕ) :
    error (SiteTrace.trace (sea m) variance) bd (L j) 0 =
      ∑' k, Sampling.weight (coeff (filled E)) k * defect bd L j k := by
  have hp : 0 < (L j:ℝ) := by exact_mod_cast p j
  rw [error,ColdVariance.trace_variance m,ColdVariance.variance_mean op bd m hp,
    TubeAbsolute.projector_mean_eq]
  exact Sampling.trace_sub_mean_eq_defect ((L j:ℝ) • D) (op.smul₀ hp.ne').measurableSet
    (bd.smul₀ (L j:ℝ)).measure_lt_top (sites bd (L j)) (ConvexSample.sampled bd (L j))
    (coeff (filled E)) (hermitian _) (projection m).summable (projection m).tsum_eq _ _

variable {E : Set (UnitAddTorus (Fin 2))} (m : MeasurableSet E)

omit A in
theorem good_variance :
    Tendsto (fun j => error (SiteTrace.trace (sea m) variance) bd (N j) 0) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := control (bd:=bd) op sm N u.posn
  let w := Sampling.weight (coeff (filled E))
  have t (k : Z) : Tendsto (fun j => w k * defect bd N j k) atTop (𝓝 0) := by
    have a : Tendsto (fun j => defect bd N j k) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [exhaust_eventually k] with j hj
      rw [Real.norm_eq_abs]
      exact u.good j k hj
    simpa only [mul_zero] using a.const_mul (w k)
  have d (j : ℕ) (k : Z) : ‖w k * defect bd N j k‖ ≤ w k * C := by
    have q : 0 ≤ w k := Complex.normSq_nonneg _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg q]
    exact mul_le_mul_of_nonneg_left (hC j k) q
  simp_rw [eval_var op m N u.posn]
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    ((projection m).summable.mul_right C) t (Eventually.of_forall d)

/-- All seas are tested on the same sequence. No second-harmonic
nonvanishing hypothesis is needed. -/
theorem bad_variance {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ j in atTop, Sampling.weight (coeff (filled E)) horizontal / 20 - ε ≤
      error (SiteTrace.trace (sea m) variance) bd (M j) 0 := by
  obtain ⟨C,hC⟩ := control (bd:=bd) op sm M u.posm
  let w := Sampling.weight (coeff (filled E))
  have q (k : Z) : 0 ≤ w k := Complex.normSq_nonneg _
  let δ := ε / (2*(1+w horizontal))
  have pos : 0 < 2*(1+w horizontal) := by linarith [q horizontal]
  have dp : 0 < δ := div_pos p pos
  have r := isolate w q (projection m).summable (defect bd M) hC
    (sign A op sm u) horizontal dp
  filter_upwards [r,horizontal_gap A op sm u dp] with j a b
  rw [eval_var op m M u.posm]
  apply le_trans _ a
  have y : δ * (2*(1+w horizontal)) = ε := div_mul_cancel₀ _ pos.ne'
  change w horizontal / 20 - ε ≤ _
  linarith only [y, p, mul_le_mul_of_nonneg_left b (q horizontal)]

theorem bad_entropy {α : ℝ} (ha : 0 < α) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ j in atTop, Sampling.weight (coeff (filled E)) horizontal / 20 - ε ≤
      error (SiteTrace.trace (sea m) (entropy α)) bd (M j) 0 := by
  have h := DiscrepancyBounds.filled op bd sm m ha (real_large u.largem)
    (θ:=fun _ => 0) (fun _ => zero_cell)
  obtain ⟨_,_,z⟩ := h (ε/2) (by positivity)
  filter_upwards [z,bad_variance A op sm u m (show 0 < ε/2 by positivity)] with j a b
  linarith only [a.2.1,b]

omit A in
theorem good_entropy {α : ℝ} (ha : 0 < α) :
    Tendsto (fun j => error (SiteTrace.trace (sea m) (entropy α)) bd (N j) 0)
      atTop (𝓝 0) :=
  (DiscrepancyBounds.vanishing (DiscrepancyBounds.filled op bd sm m ha
    (real_large u.largen) (θ:=fun _ => 0) (fun _ => zero_cell))).mpr
      (good_variance op sm u m)

#print axioms horizontal_gap
#print axioms bad_variance
#print axioms bad_entropy
#print axioms good_entropy

end Lattice.BadLower
