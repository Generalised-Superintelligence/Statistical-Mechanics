module

public import Lattice.LevelCrossover
public import Lattice.SamplingDefectSmooth
public import Lattice.CrossUniversal
public import Lattice.CrossUniversalZero

/-!
# A single sampling criterion throughout the crossover
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology UnitAddTorus
open scoped Classical Pointwise ContDiff
open Lattice.Crystal
open Lattice.LevelBand
open scoped ENNReal RealInnerProductSpace
open Lattice.Sampling Lattice.Symbol Lattice.Surface Lattice.LevelChart
open Lattice.Rescale Lattice.ConvexSample Lattice.Atoms
open Continuum.GraphWindow (Patch Smooth)
open Continuum.GraphWeights (Partition)
open Lattice.ColdVariance (halfArea)
open Lattice.FermiDirac (fermi)
open Continuum.Directions (width)
open Lattice.Cooling (occupation)
namespace Lattice.CrossCriterion

variable {d : Type*} [Fintype d] [Nonempty d] {D : Set (d → ℝ)}
    {P : Finset (Patch (region D))} {g : UnitAddTorus d → ℝ}
    (A : Partition P) (a : Coordinates g)

/-- At zero temperature the thermal loss is zero by definition.
The positive-temperature kernel has a removable limit there. -/
def prediction (L T : ℝ) :=
  if T = 0 then CrossUniversal.coldPrediction a.σ a.S A g L
  else CrossUniversal.prediction a.σ a.S A g L T

omit [Nonempty d] [Fintype d] in
theorem occupancy {g : UnitAddTorus d → ℝ} {T : ℝ} (p : 0 < T) :
    occupation g 0 T = fermi g T := by
  unfold occupation fermi
  simp [p.ne']

omit [Nonempty d] [Fintype d] in
theorem zero {g : UnitAddTorus d → ℝ} : occupation g 0 0 = LevelCooling.cold g := by
  rw [occupation,ite_eq_left rfl]
  rfl

variable (op : IsOpen D) (bd : Bornology.IsBounded D)
    (ne : D.Nonempty) (sm : Smooth (region D))
include op ne sm

theorem mean_error {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {T : ℕ → ℝ} (pos : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun n => areaInv d (L n) * Surface.average (occupation g 0 (T n)) (sites bd (L n)) -
      prediction A a (L n) (T n)) atTop (𝓝 0) := by
  obtain ⟨C,_,c,_,warm⟩ :=
    CrossUniversal.crossover a.σ a.S A op bd ne sm a.haarChart a.lower 1
  obtain ⟨B,_,b,_,cold⟩ :=
    CrossUniversal.zero_crossover a.σ a.S A op bd sm a.haarChart a.lower
  have x : Tendsto (fun n => 1 / L n ^ (1/3:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ)) |>.comp large)
  have y : Tendsto (fun n => T n ^ (1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1/4) (by right; norm_num)).tendsto.comp cool
  have h := (x.add y).const_mul (C+B)
  rw [add_zero,mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h
  filter_upwards [cool.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  rw [Real.norm_eq_abs]
  have lp := zero_lt_one.trans_le (size n)
  have tp := pos n
  rcases tp.eq_or_lt with t|t
  · rw [← t,zero,prediction,ite_eq_left rfl]
    refine (cold (L n) (size n)).1.trans ?_
    rw [div_eq_mul_one_div]
    gcongr <;> linarith
  · rw [occupancy t,prediction,ite_eq_right t.ne']
    exact (warm (L n) (size n) (T n) t hn.le).2.1.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right b) (by positivity))

theorem criterion {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {T : ℕ → ℝ} (pos : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell) :
    Tendsto (fun n => areaInv d (L n) * excess (occupation g 0 (T n)) (sites bd (L n) (θ n)) -
      prediction A a (L n) (T n)) atTop (𝓝 0) ↔
    ∀ h, coeff (filled (Cooling.seaSet g 0)) h ≠ 0 →
      Tendsto (fun n => areaInv d (L n) * (crossings (sites bd (L n) (θ n)) h : ℝ))
        atTop (𝓝 (width (halfArea A) (vec h))) := by
  obtain ⟨K,h⟩ := ColdVariance.chosen_model A op bd sm
  have w (x : EuclideanSpace ℝ d) :
      |Continuum.Dilation.loss volume (region D) x - width (halfArea A) x| ≤ K * ‖x‖^2 := by
    have f : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bd.measure_lt_top
    have v := h.residue x
    rwa [Continuum.SpectralBody.deficit_eq (Atoms.opened op).measurableSet f] at v
  obtain ⟨_,hC⟩ := TubeCounting.smooth_bound D op bd sm
  have cr := Cooling.criterion (fun n => L n • D)
    (fun n => (op.smul₀ (zero_lt_one.trans_le (size n)).ne').measurableSet)
    (fun n => (bd.smul₀ (L n)).measure_lt_top)
    (fun n => sites bd (L n)) (fun n => sampled bd (L n)) a.haarChart.regular
    (LevelCooling.zero_level a.haarChart a.lower) pos cool (fun n => areaInv d (L n))
    (fun n => by unfold areaInv; positivity [zero_lt_one.trans_le (size n)]) θ
    (fun y => width (halfArea A) (vec y))
    (fun n y => hC (L n) (size n) (θ n) (ht n) y)
    (TubeCounting.continuum_ray D op _ K w large)
  simp only [Sampling.weight,ne_eq,Complex.normSq_eq_zero] at cr
  rw [← cr]
  have av := mean_error A a op bd ne sm large size pos cool
  constructor
  · intro t
    simpa only [sub_sub_sub_cancel_right,← mul_sub,sub_self] using t.sub av
  · intro t
    simpa only [mul_sub,sub_add_sub_cancel,add_zero] using t.add av

#print axioms criterion

theorem extra_cost {L : ℕ → ℝ} (large : Tendsto L atTop atTop) (size : ∀ n, 1 ≤ L n)
    {T : ℕ → ℝ} (pos : ∀ n, 0 ≤ T n) (cool : Tendsto T atTop (𝓝 0))
    {θ : ℕ → d → ℝ} (ht : ∀ n, θ n ∈ unitCell)
    (E : (d → ℤ) → ℝ)
    (count : ∀ h, Tendsto (fun n => areaInv d (L n) * (crossings (sites bd (L n) (θ n)) h : ℝ))
      atTop (𝓝 (width (halfArea A) (vec h) + E h))) :
    (∀ h, 0 ≤ E h) ∧
      Summable (fun h => Sampling.weight (coeff (filled (Cooling.seaSet g 0))) h * E h) ∧
      Tendsto (fun n => areaInv d (L n) * excess (occupation g 0 (T n)) (sites bd (L n) (θ n)) -
        prediction A a (L n) (T n)) atTop
        (𝓝 (∑' h, Sampling.weight (coeff (filled (Cooling.seaSet g 0))) h * E h)) := by
  obtain ⟨K,h⟩ := ColdVariance.chosen_model A op bd sm
  have w (x : EuclideanSpace ℝ d) :
      |Continuum.Dilation.loss volume (region D) x - width (halfArea A) x| ≤ K * ‖x‖^2 := by
    have f : volume (region D) < ⊤ := (Atoms.size op.measurableSet).trans_lt bd.measure_lt_top
    have v := h.residue x
    rwa [Continuum.SpectralBody.deficit_eq (Atoms.opened op).measurableSet f] at v
  obtain ⟨lo,su,t⟩ := SamplingDefect.smooth_cooling_limit D op bd sm
    (halfArea A) K w large size ht a.haarChart.regular
    (LevelCooling.zero_level a.haarChart a.lower) pos cool E count
  refine ⟨lo,su,?_⟩
  simpa only [mul_sub,sub_add_sub_cancel,add_zero] using
    t.add (mean_error A a op bd ne sm large size pos cool)

#print axioms extra_cost

end Lattice.CrossCriterion
