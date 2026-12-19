module

public import Lattice.RationalThermal

/-!
# A uniformly accurate short-range quotient for all temperatures
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace ContinuousLinearMap UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace lp
open Lattice.Symbol Lattice.LatticeFourier
open Lattice.CropBox (Grid)
open Lattice.RationalDegree (Band)
open Lattice.Propagation
open Lattice.PropagationFourier
open scoped ContDiff Lattice.Symbol
open Lattice.Atoms (vec)
open Lattice.FlowLogistic (p p_nonneg p_le_one)
open Lattice.RationalGate (approx approx_unit)
open Lattice.FlowRelative (distance)
open Lattice.Cooling (occupation valid)
open Lattice.RationalThermal
open Continuum.ThresholdBand
namespace Lattice.PropagationThermal

variable {d : Type*} [Fintype d] {e a b c : UnitAddTorus d → ℝ} {μ T H : ℝ}

/-- Only the first-order integrated cooling estimate is needed for this step. -/
def CoolingControl (e : UnitAddTorus d → ℝ) (μ : ℝ) : Prop :=
  ∃ H ≥ 0, ∀ t : ℝ, 0 < t → distance (occupation e μ t) (occupation e μ 0) ≤ H*t

theorem chart {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]
    {S : Continuum.SinhWindow.Surface X (EuclideanSpace ℝ d)} {K r : ℝ}
    (ch : Chart volume σ S (fun t => e t-μ) (ThresholdVariance.shift (fun t => e t-μ)) K r)
    (hK : 2 ≤ K) : CoolingControl e μ := by
  refine ⟨max 0 (LevelCooling.constant ch),le_max_left ..,fun t ht => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le)
  refine le_trans (le_of_eq ?_) (LevelCooling.distance_bound ch hK ht)
  apply integral_congr_ae
  filter_upwards with x
  simp [occupation,ht.ne',LevelCooling.distance,LevelCooling.cold,Cooling.seaSet,
    FermiDirac.fermi,filled,Set.indicator_apply,sub_neg,one_div]

theorem triangle (ha : Occupation a) (hb : Occupation b) (hc : Occupation c) :
    distance a c ≤ distance a b + distance b c := by
  unfold FlowRelative.distance
  refine le_trans ?_ (integral_add (ha.integral.sub hb.integral).abs (hb.integral.sub hc.integral).abs).le
  exact integral_mono (ha.integral.sub hc.integral).abs
    ((ha.integral.sub hb.integral).abs.add (hb.integral.sub hc.integral).abs)
      (fun _ => abs_sub_le ..)

theorem clipping (me : Measurable e) (hH : 0 ≤ H)
    (cool : ∀ t : ℝ, 0 < t → distance (occupation e μ t) (occupation e μ 0) ≤ H*t)
    {u : ℝ} (hu : 0 < u) (ht : 0 ≤ T) :
    distance (occupation e μ T) (occupation e μ (max T u)) ≤ 2*H*u := by
  rcases le_total u T with h|h
  · rw [max_eq_left h]
    simpa [FlowRelative.distance] using (show 0 ≤ 2*H*u by positivity)
  rw [max_eq_right h]
  refine (triangle (valid me ..) (valid me μ 0) (valid me ..)).trans ?_
  have b : distance (occupation e μ T) (occupation e μ 0) ≤ H*u := by
    rcases ht.eq_or_lt with a|a
    · subst T;simpa [FlowRelative.distance] using (show 0 ≤ H*u by positivity)
    exact (cool _ a).trans (mul_le_mul_of_nonneg_left h hH)
  have z : distance (occupation e μ 0) (occupation e μ u) ≤ H*u := by
    simpa only [FlowRelative.distance,abs_sub_comm (occupation e μ 0 _)] using cool u hu
  linarith

theorem approximable (he : ContDiff ℝ ∞ (e ∘ Angular.wrap)) (hc : CoolingControl e μ)
    (k : ℕ) : ∃ L ≥ 0, ∀ n : ℕ, 1 ≤ n → ∀ T : ℝ, 0 ≤ T →
      ∃ a : UnitAddTorus d → ℝ, Continuous a ∧ Narrow (fun t => (a t:ℂ)) n ∧
        distance (occupation e μ T) (fun t => approx n (a t)) ≤ L/(n:ℝ)^k := by
  let f := fun t => e t-μ
  have hf : ContDiff ℝ ∞ (f ∘ Angular.wrap) := he.sub contDiff_const
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (WarmSmooth.continuous hf).continuousOn
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left ..
  obtain ⟨C,hC,b⟩ := PropagationSmooth.dispersion hf (k+k)
  obtain ⟨K,hK,exp⟩ := growth (k+k)
  obtain ⟨H,hH,cool⟩ := hc
  refine ⟨2*H+(C+(2+(M+C))*K),by positivity,?_⟩
  intro n hn T ht
  let t := max T (1/(n:ℝ)^k)
  have hu : 1/(n:ℝ)^k ≤ t := le_max_right ..
  have tp : 0 < t := lt_of_lt_of_le (by positivity) hu
  obtain ⟨v,vcont,w,hv⟩ := b n hn
  have va : Continuous (fun x => v x/t) := vcont.div_const _
  have narrow : Narrow (fun x => (↑(v x/t):ℂ)) n := by
    simp only [Complex.ofReal_mul,div_eq_inv_mul]
    exact scaled w _
  refine ⟨_,va,narrow,?_⟩
  have me := (WarmSmooth.continuous he).measurable
  have occ : Occupation (fun x => approx n (v x/t)) :=
    ⟨((RationalDegree.approx_continuous n).comp va).measurable,fun x => approx_unit ..⟩
  refine (triangle (valid me ..) (valid me μ t) occ).trans ?_
  rw [add_div,← mul_one_div (2*H)]
  refine add_le_add (clipping me hH cool (by positivity) ht) ?_
  let l := (C+(2+(M+C))*K)/(n:ℝ)^k
  have h : distance (occupation e μ t) (fun x => approx n (v x/t)) ≤
      ∫ _ : UnitAddTorus d, l := by
    apply integral_mono_ae ((valid me μ t).integral.sub occ.integral).abs (integrable_const l)
    filter_upwards [hv] with x hx
    have ax : |f x| ≤ M := (hB x (Set.mem_univ _)).trans (le_max_right ..)
    rw [occupation,ite_eq_right tp.ne']
    exact thermal hn hu hC hM ax hx (exp n)
  simpa only [integral_const,probReal_univ,one_smul] using h

#print axioms chart
#print axioms approximable

end Lattice.PropagationThermal
